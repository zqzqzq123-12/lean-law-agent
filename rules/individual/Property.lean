-- 境内个人不动产。调用时分别核对税种、所属年度、法律上主体及凭证。
namespace CN.Ind.Property

inductive Tax where
  | house | urbanLand | landGain | stamp
  deriving DecidableEq, Repr

inductive Action where
  | privateUse | businessUse | letOut | rentIn | sell | buy | unclear
  deriving DecidableEq, Repr

structure Facts where
  action : Action := .unclear
  standardCase : Option Bool := none
  housing : Option Bool := none
  inZone : Option Bool := none
  pilot : Option Bool := none
  localExempt : Option Bool := none
  half : Option Bool := none
  rentFen : Option Nat := none
  residualFen : Option Nat := none
  area100 : Option Nat := none
  annualFenPerM2 : Option Nat := none
  documentFen : Option Nat := none
  proceedsFen : Option Nat := none
  deductionsFen : Option Nat := none

inductive Result where
  | exempt | temporaryExempt | notSeller | outside | unknown | localReview | invalid
  | amount (fen : Nat)
  | fraction (numerator denominator : Nat) -- 精确分数，单位为分。申报取整另核。
  deriving DecidableEq, Repr

private def exactTax (n d : Nat) : Result :=
  if d = 0 then .invalid
  else if n % d = 0 then .amount (n / d)
  else .fraction n d

-- 本函数只用于可叠加六税两费的三种税，按原有优惠后的税额再折半。
private def reduced (half : Option Bool) (n d : Nat) : Result :=
  if half = some true then exactTax n (2 * d)
  else if half = some false then exactTax n d
  else .unknown

private def charge (half : Option Bool) (base : Option Nat) (n d : Nat) : Result :=
  match base with
  | none => .unknown
  | some x => if x = 0 then .invalid else reduced half (x * n) d

private def house (f : Facts) : Result :=
  if f.action ≠ .letOut ∧ f.action ≠ .privateUse ∧ f.action ≠ .businessUse then .outside
  else if f.housing = some true ∧ f.pilot ≠ some false then .localReview
  else if f.action = .privateUse then .exempt
  else if f.action = .businessUse then charge f.half f.residualFen 12 1000
  else if f.housing = some true then charge f.half f.rentFen 4 100
  else charge f.half f.rentFen 12 100

private def urbanLand (f : Facts) : Result :=
  if f.action ≠ .letOut ∧ f.action ≠ .privateUse ∧ f.action ≠ .businessUse then .outside
  else if f.action = .letOut ∧ f.housing = some true then .exempt
  else if f.action = .privateUse ∧ f.housing = some true ∧ f.localExempt = none then .localReview
  else if f.action = .privateUse ∧ f.housing = some true ∧ f.localExempt = some true then .exempt
  else if f.area100 = some 0 ∨ f.annualFenPerM2 = some 0 then .invalid
  else if f.area100 = none ∨ f.annualFenPerM2 = none then .unknown
  else reduced f.half (f.area100.getD 0 * f.annualFenPerM2.getD 0) 100

-- 实施细则第十条。增值额和扣除项目金额均为分，返回税额的百分之一分单位数。
def gainHundredths (gain deductions : Nat) : Nat :=
  if 2 * gain ≤ deductions then 30 * gain
  else if gain ≤ deductions then 40 * gain - 5 * deductions
  else if gain ≤ 2 * deductions then 50 * gain - 15 * deductions
  else 60 * gain - 35 * deductions

private def landGain (f : Facts) : Result :=
  if f.action = .buy then .notSeller
  else if f.action ≠ .sell then .outside
  else if f.housing = some true then .temporaryExempt
  else if f.proceedsFen = some 0 ∨ f.deductionsFen = some 0 then .invalid
  else if f.proceedsFen = none ∨ f.deductionsFen = none then .unknown
  else
    let d := f.deductionsFen.getD 0
    let g := f.proceedsFen.getD 0 - d -- 收入不超过扣除时无正增值。
    exactTax (gainHundredths g d) 100

private def stamp (f : Facts) : Result :=
  if f.action = .buy ∨ f.action = .sell then
    if f.housing = some true then .temporaryExempt
    else charge f.half f.documentFen 5 10000
  else if f.action = .letOut ∨ f.action = .rentIn then
    if f.housing = some true then .exempt
    else charge f.half f.documentFen 1 1000
  else .outside

def assess (year : Nat) (tax : Tax) (f : Facts) : Result :=
  if year < 2023 ∨ 2027 < year then .outside
  else if f.standardCase = some false then .outside
  else if f.standardCase = none ∨ f.action = .unclear ∨ f.housing = none then .unknown
  else if (tax = .house ∨ tax = .urbanLand) ∧ f.inZone = none then .unknown
  else if (tax = .house ∨ tax = .urbanLand) ∧ f.inZone = some false then .outside
  else match tax with
    | .house => house f
    | .urbanLand => urbanLand f
    | .landGain => landGain f
    | .stamp => stamp f

-- 任何符合范围的个人住房出售，均不要求以购入价、持有年数或减半资格补足这两项暂免。
theorem saleRelief (year : Nat) (h : ¬ (year < 2023 ∨ 2027 < year)) (f : Facts) :
    let s := {f with action := .sell, housing := some true, standardCase := some true}
    assess year .landGain s = .temporaryExempt ∧ assess year .stamp s = .temporaryExempt := by
  dsimp only
  unfold assess
  rw [ite_eq_right h, ite_eq_right h]
  exact ⟨rfl, rfl⟩

theorem gainUnaffectedByHalf (f : Facts) :
    landGain {f with half := some true} = landGain {f with half := some false} := rfl

theorem privatePilotReview (f : Facts) :
    house {f with action := .privateUse, housing := some true, pilot := none} = .localReview := rfl

-- 以下均为独立的合成测试。
private def home : Facts :=
  {standardCase := some true, housing := some true, inZone := some true, pilot := some false,
   action := .letOut, rentFen := some 1000000, half := some false}

private def shop : Facts :=
  {home with housing := some false, documentFen := some 2000000, area100 := some 1250, annualFenPerM2 := some 800}

theorem homeLease : assess 2023 .house home = .amount 40000 ∧
    assess 2027 .house {home with half := some true} = .amount 20000 ∧
    assess 2026 .house {home with half := none} = .unknown := by decide

theorem homeLeaseExempt : assess 2026 .urbanLand home = .exempt ∧
    assess 2026 .stamp home = .exempt ∧
    assess 2026 .stamp {home with action := .rentIn} = .exempt := by decide

theorem privateUse : assess 2026 .house {home with action := .privateUse} = .exempt ∧
    assess 2026 .house {home with action := .privateUse, pilot := some true} = .localReview ∧
    assess 2026 .house {home with pilot := none} = .localReview := by decide

theorem privateLand :
    assess 2026 .urbanLand {home with action := .privateUse} = .localReview ∧
    assess 2026 .urbanLand {home with action := .privateUse, localExempt := some true} = .exempt ∧
    assess 2026 .urbanLand {home with action := .privateUse, localExempt := some false, area100 := some 1000, annualFenPerM2 := some 800} = .amount 8000 := by decide

theorem trade : assess 2026 .house shop = .amount 120000 ∧
    assess 2026 .house {shop with action := .businessUse, residualFen := some 10000000} = .amount 120000 ∧
    assess 2026 .urbanLand shop = .amount 10000 ∧
    assess 2026 .urbanLand {shop with half := some true} = .amount 5000 := by decide

theorem stampRates : assess 2026 .stamp shop = .amount 2000 ∧
    assess 2026 .stamp {shop with action := .sell} = .amount 1000 ∧
    assess 2026 .stamp {shop with action := .buy, half := some true} = .amount 500 ∧
    assess 2026 .stamp {shop with documentFen := some 1} = .fraction 1 1000 := by decide

theorem buyer : assess 2026 .stamp {home with action := .buy} = .temporaryExempt ∧
    assess 2026 .landGain {home with action := .buy} = .notSeller ∧
    assess 2026 .landGain {shop with action := .sell} = .unknown := by decide

theorem thresholds :
    gainHundredths 5000 10000 = 150000 ∧ gainHundredths 5001 10000 = 150040 ∧
    gainHundredths 10000 10000 = 350000 ∧ gainHundredths 10001 10000 = 350050 ∧
    gainHundredths 20000 10000 = 850000 ∧ gainHundredths 20001 10000 = 850060 := by decide

theorem actualGain : assess 2026 .landGain {shop with action := .sell, half := some true, proceedsFen := some 40000, deductionsFen := some 10000} = .amount 14500 ∧
    assess 2026 .landGain {shop with action := .sell, proceedsFen := some 8000, deductionsFen := some 10000} = .amount 0 := by decide

theorem missing : assess 2026 .stamp {home with housing := none} = .unknown ∧
    assess 2026 .house {home with inZone := none} = .unknown ∧
    assess 2026 .urbanLand {shop with area100 := none} = .unknown ∧
    assess 2026 .house {home with standardCase := none} = .unknown ∧
    assess 2026 .urbanLand {shop with area100 := some 0} = .invalid := by decide

theorem edges : assess 2022 .house home = .outside ∧ assess 2028 .stamp home = .outside ∧
    assess 2026 .house {home with inZone := some false} = .outside ∧
    assess 2026 .house {home with standardCase := some false} = .outside := by decide

end CN.Ind.Property
