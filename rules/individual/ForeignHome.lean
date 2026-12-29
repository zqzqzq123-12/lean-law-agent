-- 个人直接出售境外不动产。每人每次单列，人民币分。税额止于抵免前。
namespace CN.Individual.ForeignHome

-- 依不动产所在地认定来源，间接转让或地点不明不作推断。
def foreignSource (year : Nat) (direct abroad : Option Bool) : Option Bool :=
  if 2019 ≤ year ∧ direct = some true then abroad else none

-- 个人已核金额不再分配。允许每个项目使用不同的已核准比例。
inductive Entry where
  | unknown
  | personal (fen : Nat)
  | shared (whole numerator denominator : Nat)

def allocate : Entry → Option Nat
  | .unknown => none
  | .personal x => some x
  | .shared x n d =>
    if 0 < n ∧ n ≤ d ∧ x * n % d = 0 then some (x * n / d) else none

structure Facts where
  year : Nat
  direct : Option Bool := none
  abroad : Option Bool := none
  resident : Option Bool := none
  inScope : Option Bool := none
  ordinary : Option Bool := none
  price : Entry := .unknown
  cost : Entry := .unknown
  fees : Entry := .unknown

inductive Result where
  | outside
  | pending
  | exempt
  | fractional (base : Nat)
  | amount (base tax : Nat)
  deriving DecidableEq, Repr

def due (price cost fees : Nat) : Result :=
  let gain := price - (cost + fees)
  if gain / 5 * 5 = gain then .amount gain (gain / 5) else .fractional gain

def fromAmounts (price cost fees : Entry) : Option Result := do
  let p ← allocate price
  let c ← allocate cost
  let k ← allocate fees
  return if p = 0 then .pending else due p c k

def assess (f : Facts) : Result :=
  if f.year < 2019 ∨ f.direct = some false ∨ f.abroad = some false ∨ f.resident = some false
      ∨ f.ordinary = some false then .outside
  else if foreignSource f.year f.direct f.abroad ≠ some true ∨ f.resident ≠ some true
      ∨ f.ordinary ≠ some true then .pending
  else if f.inScope = none then .pending
  else if f.inScope = some false then .exempt
  else (fromAmounts f.price f.cost f.fees).getD .pending

-- 只有计税完成后才回传本笔金额。免税项目所负境外税款须另作排除。
def taxBeforeCredit : Result → Option Nat
  | .amount _ tax => some tax
  | .exempt => none
  | .pending => none
  | .outside => none
  | .fractional _ => none

theorem situsControls (y : Nat) (place : Option Bool) (h : 2019 ≤ y) :
    foreignSource y (some true) place = place := ite_eq_left ⟨h,rfl⟩

theorem indirectNotDecided (y : Nat) (place : Option Bool) :
    foreignSource y (some false) place = none :=
  ite_eq_right fun h => Bool.noConfusion (Option.some.inj h.2)

theorem personalNotProratedAgain (n : Nat) :
    allocate (.personal n) = some n := rfl

theorem unknownCost (p fees : Entry) :
    assess ⟨2025,some true,some true,some true,some true,some true,p,.unknown,fees⟩ =
      .pending := by
  change (fromAmounts p .unknown fees).getD .pending = _
  unfold fromAmounts
  cases allocate p <;> rfl

theorem noPositiveGain (p c k : Nat) (h : p ≤ c + k) :
    due p c k = .amount 0 0 := by
  unfold due
  have zero : p - (c + k) = 0 :=
    Nat.le_antisymm (Nat.le_trans (Nat.sub_le_sub_right h (c + k))
      (Nat.le_of_eq (Nat.sub_self _))) (Nat.zero_le _)
  rw [zero]
  decide

theorem exactFifth (p c k : Nat) (h : (p - (c + k)) / 5 * 5 = p - (c + k)) :
    due p c k = .amount (p - (c + k)) ((p - (c + k)) / 5) := ite_eq_left h

theorem taxIdentity (p c k b t : Nat) (h : due p c k = .amount b t) :
    b = p - (c + k) ∧ t * 5 = b := by
  unfold due at h
  dsimp only at h
  by_cases div : (p - (c + k)) / 5 * 5 = p - (c + k)
  · rw [ite_eq_left div] at h
    cases h
    exact ⟨rfl, div⟩
  · rw [ite_eq_right div] at h
    cases h

theorem scopeNeeded (p c k : Entry) :
    assess ⟨2026,some true,some true,some true,none,some true,p,c,k⟩ = .pending := by rfl

theorem reliefConfirmed (p c k : Entry) :
    assess ⟨2026,some true,some true,some true,some false,some true,p,c,k⟩ = .exempt := by rfl

theorem exemptCannotSupplyCredit :
    taxBeforeCredit .exempt = none ∧ taxBeforeCredit .pending = none := ⟨rfl,rfl⟩

theorem validSale :
    assess ⟨2019,some true,some true,some true,some true,some true,
      .personal 90000000,.personal 60000000,.personal 1000000⟩ =
      .amount 29000000 5800000 := by decide

theorem differentShares :
    assess ⟨2025,some true,some true,some true,some true,some true,
      .shared 300000000 1 2,.shared 200000000 2 5,.personal 2000000⟩ =
      .amount 68000000 13600000 := by decide

theorem badShares :
    allocate (.shared 100 1 0) = none ∧ allocate (.shared 100 0 2) = none ∧
    allocate (.shared 100 3 2) = none ∧ allocate (.shared 100 1 3) = none := by decide

theorem fractionalTax :
    due 105 100 0 = .amount 5 1 ∧ due 106 100 0 = .fractional 6 ∧
    taxBeforeCredit (due 106 100 0) = none := by decide

theorem missingFees :
    assess ⟨2026,some true,some true,some true,some true,some true,
      .personal 200,.personal 100,.unknown⟩ = .pending := by decide

theorem domesticNotIncluded :
    assess {year := 2026, direct := some true, abroad := some false} = .outside := by decide

theorem nonresidentNotIncluded :
    assess {year := 2026, direct := some true, abroad := some true,
            resident := some false, inScope := some false} = .outside := by decide

theorem incompleteStatus :
    assess {year := 2025, direct := some true, abroad := some true,
            ordinary := some true, inScope := some false} = .pending := by decide

theorem noSpecialTreatment :
    assess {year := 2025, direct := some true, abroad := some true,
            resident := some true, ordinary := some false} = .outside := by decide

theorem scopeDate : foreignSource 2018 (some true) (some true) = none ∧
    assess {year := 2018} = .outside := by decide

end CN.Individual.ForeignHome
