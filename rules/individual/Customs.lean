-- 2026 年中国大陆进境与进口。金额为人民币分，货物从价比例税率为基点。
namespace CN.Individual.Customs

-- 海关通常定居地及往返事实独立认定。港澳指进境路线，非旅客身份。
inductive Journey where
  | ordinary | hkMacao | special
  deriving DecidableEq, Repr

structure Traveller where
  returnsHomeInside : Option Bool
  journey : Option Journey
  age : Option Nat
  entries15 : Option Nat
  crew : Option Bool

inductive Allowance where
  | value (outside : Nat) (combined : Option Nat)
  | travelNeeds | serviceNeeds
  deriving DecidableEq, Repr

def allowance (year : Nat) (t : Traveller) : Option Allowance := do
  if year ≠ 2026 then failure
  let j ← t.journey
  if j = .special then failure
  if ← t.crew then return .serviceNeeds
  let n ← t.entries15
  if n = 0 then failure
  if n > 1 then return .travelNeeds
  if (← t.age) < 18 then return .travelNeeds
  if ← t.returnsHomeInside then
    if j = .hkMacao then return .value 1_200_000 (some 1_500_000)
    return .value 500_000 (some 800_000)
  return .value 200_000 none

-- 仅判断居民符合购物条件时两道金额上限，口岸店的额度不能挪给境外购买。
def shopWithin (year : Nat) (t : Traveller) (outside shop : Option Nat) : Option Bool := do
  let result ← allowance year t
  match result with
  | .value limit available =>
    let total ← available
    let a ← outside
    let b ← shop
    return decide (a ≤ limit ∧ a + b ≤ total)
  | .travelNeeds | .serviceNeeds => none

inductive Treatment where
  | personal     -- 海关审核合理自用，适用普通简易征收规则
  | goods        -- 办法第十五条
  | separate     -- 另有规定或不适用
  deriving DecidableEq, Repr

inductive Decision where
  | free
  | combined (base tax : Nat)
  | goodsRules | needsOnly | overPostalLimit | review
  deriving DecidableEq, Repr

-- 单一综合税率。无足够证据分摊、多税率或非整分时不得假定舍入。
def combined (postal : Bool) (base : Nat) (ratePct : Option Nat) : Decision :=
  match ratePct with
  | none => .review
  | some rate =>
    if (rate = 13 ∨ rate = 20 ∨ rate = 50) ∧ base * rate % 100 = 0 then
      let tax := base * rate / 100
      if postal ∧ tax ≤ 5_000 then .free else .combined base tax
    else .review

-- single 仅用于一件不可分割物或可按超出金额明确拆分的物品。
def luggage (year : Nat) (t : Traveller) (kind : Option Treatment)
    (outside : Option Nat) (single : Option Bool) (ratePct : Option Nat) : Decision :=
  if year ≠ 2026 then .review
  else match kind.getD .separate with
    | .goods => .goodsRules
    | .personal =>
      match allowance year t with
      | some (.value limit _) =>
        match outside with
        | none => .review
        | some v =>
        if v ≤ limit then .free
        else match single with
          | some true => combined false v ratePct
          | some false => combined false (v - limit) ratePct
          | none => .review
      | some .serviceNeeds | some .travelNeeds => .needsOnly
      | none => .review
    | .separate => .review

def parcel (year : Nat) (kind : Option Treatment) (value : Option Nat)
    (single : Option Bool) (ratePct : Option Nat) : Decision :=
  if year ≠ 2026 then .review
  else match kind.getD .separate with
    | .goods => .goodsRules
    | .separate => .review
    | .personal =>
      match value with
      | none => .review
      | some v =>
      if v ≤ 200_000 ∨ single = some true then combined true v ratePct
      else if single = some false then .overPostalLimit else .review

-- 本人作为一般进口货物收货人。一票一个税号、一般从价、无减免。
-- 小额税款须逐税种核查起征点，留待审查，不向下游传入未核定的税额。
private def roundFen (n d : Nat) : Nat := (2 * n + d) / (2 * d)

def goodsTaxes (year : Nat) (ordinaryConsignee : Option Bool)
    (price dutyBP exciseBP vatBP : Option Nat) : Option (Nat × Nat × Nat) := do
  if year ≠ 2026 ∨ ordinaryConsignee ≠ some true then failure
  let p ← price
  let d ← dutyBP
  let c ← exciseBP
  let v ← vatBP
  if p = 0 ∨ c ≥ 10_000 ∨ (v ≠ 900 ∧ v ≠ 1300) then failure
  let duty := roundFen (p * d) 10_000
  let excise := roundFen ((p + duty) * c) (10_000 - c)
  let vat := roundFen ((p + duty + excise) * v) 10_000
  if (d = 0 ∨ duty > 5_000) ∧ (c = 0 ∨ excise > 5_000) ∧ vat > 5_000 then
    return (duty, excise, vat)
  none

inductive Role where
  | domesticBuyerOnly | producer | commissioningParty | importer | designatedSeller
  deriving DecidableEq, Repr

-- 仅对已确认该环节属消费税范围的商品辨别主体，不判断税负转嫁金额。
def excisePayer (year : Nat) (role : Option Role) : Option Bool :=
  if year ≠ 2026 then none else role.map fun r => decide (r ≠ .domesticBuyerOnly)

inductive Licence where
  | valid | newEntry | expiredInPort
  deriving DecidableEq, Repr

inductive ShipAction where
  | verify | claimExemption | apply (tax : Nat) | renew (tax : Nat)
  deriving DecidableEq, Repr

-- 只处理从境外港口入境的应税船舶。负责人办理，持有效执照时交验或核验电子信息。
def tonnage (year : Nat) (fromForeignPort : Option Bool) (licence : Option Licence)
    (otherExemption : Option Bool) (netTons fenPerTon : Option Nat) : Option ShipAction := do
  if year ≠ 2026 ∨ fromForeignPort ≠ some true then failure
  let state ← licence
  if state = .valid then return .verify
  if otherExemption = some true then return .claimExemption
  let n ← netTons
  let r ← fenPerTon
  if n = 0 ∨ r = 0 then failure
  let due := n * r
  if due < 5_000 then return .claimExemption
  if due = 5_000 ∨ otherExemption ≠ some false then failure
  if state = .expiredInPort then return .renew due
  return .apply due

theorem inLimit (t : Traveller) (v cap : Nat) (shop : Option Nat)
    (single : Option Bool) (rate : Option Nat)
    (h : allowance 2026 t = some (.value cap shop)) (small : v ≤ cap) :
    luggage 2026 t (some .personal) (some v) single rate = .free := by
  unfold luggage
  rw [h]
  exact ite_eq_left small

theorem singleFullBase (t : Traveller) (v cap : Nat) (shop rate : Option Nat)
    (h : allowance 2026 t = some (.value cap shop)) (over : ¬ v ≤ cap) :
    luggage 2026 t (some .personal) (some v) (some true) rate = combined false v rate := by
  unfold luggage
  rw [h]
  exact ite_eq_right over

theorem goodsNoAllowance (t : Traveller) (v rate : Option Nat) (single : Option Bool) :
    luggage 2026 t (some .goods) v single rate = .goodsRules := by rfl

theorem validLicence (exempt : Option Bool) (tons rate : Option Nat) :
    tonnage 2026 (some true) (some .valid) exempt tons rate = some .verify := by rfl

private def adult : Traveller := ⟨some true, some .ordinary, some 18, some 1, some false⟩

theorem ordinaryLimit : luggage 2026 adult (some .personal) (some 500000) none none = .free := by decide
theorem nonresidentLimit : allowance 2026 {adult with returnsHomeInside := some false} =
    some (.value 200000 none) := by decide
theorem singleGross : luggage 2026 adult (some .personal) (some 600000) (some true) (some 20) =
    .combined 600000 120000 := by decide
theorem onlyExcess : luggage 2026 adult (some .personal) (some 600000) (some false) (some 20) =
    .combined 100000 20000 := by decide
theorem hkShop : shopWithin 2026 {adult with journey := some .hkMacao}
    (some 1200000) (some 300000) = some true := by decide
theorem noShift : shopWithin 2026 adult (some 500001) (some 100) = some false := by decide
theorem minor : allowance 2026 {adult with age := some 17} = some .travelNeeds := by decide
theorem frequent : allowance 2026 {adult with entries15 := some 2} = some .travelNeeds := by decide
theorem missingHome : allowance 2026 {adult with returnsHomeInside := none} = none := by decide
theorem parcelFree : parcel 2026 (some .personal) (some 25000) none (some 20) = .free := by decide
theorem parcelFull : parcel 2026 (some .personal) (some 25005) none (some 20) =
    .combined 25005 5001 := by decide
theorem parcelOver : parcel 2026 (some .personal) (some 200001) (some false) (some 20) =
    .overPostalLimit := by decide
theorem goodsExample : goodsTaxes 2026 (some true) (some 1000000) (some 1000) (some 2000)
    (some 1300) = some (100000, 275000, 178750) := by decide
theorem missingExcise : goodsTaxes 2026 (some true) (some 1000000) (some 1000) none
    (some 1300) = none := by decide
theorem consumer : excisePayer 2026 (some .domesticBuyerOnly) = some false := by decide
theorem importer : excisePayer 2026 (some .importer) = some true := by decide
theorem shipRenew : tonnage 2026 (some true) (some .expiredInPort) (some false)
    (some 100) (some 150) = some (.renew 15000) := by decide
theorem shipExempt : tonnage 2026 (some true) (some .newEntry) none
    (some 20) (some 150) = some .claimExemption := by decide
theorem nextYear : goodsTaxes 2027 (some true) (some 1000000) (some 1000) (some 2000)
    (some 1300) = none := by decide

end CN.Individual.Customs
