-- 个人养老金资金账户。年内累计缴费与单笔领取均用分。
namespace CN.PIT.Pension

inductive Event where
  | contribution (paidFen : Option Nat) (voucher : Option Bool) (usedFen : Option Nat)
  | withdrawal (grossFen : Option Nat)

def validDate (date : Nat) : Bool :=
  let y := date / 10000
  let m := date / 100 % 100
  let d := date % 100
  let last := if m = 2 then (if y = 2024 then 29 else 28)
              else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31
  decide (2022 ≤ y ∧ y ≤ 2026 ∧ 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ last)

-- 税收政策追溯起日和实际可参加制度的起日分开。前者不能代替后者。
def taxCoverage (date : Nat) (pilot : Option Bool) : Option Bool :=
  if !validDate date then none
  else if 20240101 ≤ date then some true else pilot

def access (date : Nat) (pilot : Option Bool) : Option Bool :=
  if !validDate date then none
  else if date < 20221125 then some false
  else if 20241215 ≤ date then some true else pilot

-- 缴费额若超过法定上限，先核实数据，不能假定银行已受理。
def assess (date : Nat) (pilot eligible : Option Bool) (event : Event) : Option Nat :=
  if taxCoverage date pilot = some true ∧ access date pilot = some true ∧ eligible = some true then
    match event with
    | .contribution amount voucher prior => do
      let paid ← amount
      let used ← prior
      if voucher ≠ some true then none else
        if paid ≤ 1200000 ∧ used ≤ paid then some (paid - used) else none
    | .withdrawal amount => do
      let gross ← amount
      if 0 < gross ∧ gross * 3 % 100 = 0 then some (gross * 3 / 100) else none
  else none

private theorem restore (paid used : Nat) (h : used ≤ paid) : paid - used + used = paid := by
  induction used generalizing paid with
  | zero => rfl
  | succ u ih =>
    cases paid with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ p =>
      rw [Nat.succ_sub_succ_eq_sub, Nat.add_succ, ih p (Nat.le_of_succ_le_succ h)]

-- 全国实施后，限额内累计缴费等于已用扣除与剩余额度之和。
theorem contributionTotal (date paid used : Nat) (pilot : Option Bool)
    (valid : validDate date = true) (after : 20241215 ≤ date)
    (limit : paid ≤ 1200000) (prior : used ≤ paid) :
    (assess date pilot (some true) (.contribution (some paid) (some true) (some used))).map
      (fun rest => rest + used) = some paid := by
  have fromJan := Nat.le_trans (by decide : 20240101 ≤ 20241215) after
  have afterStart := Nat.le_trans (by decide : 20221125 ≤ 20241215) after
  unfold assess taxCoverage access
  rw [valid, ite_eq_left fromJan, ite_eq_right (Nat.not_lt_of_ge afterStart), ite_eq_left after]
  change (if paid ≤ 1200000 ∧ used ≤ paid then some (paid - used) else none).map
    (fun rest => rest + used) = some paid
  rw [ite_eq_left (And.intro limit prior)]
  exact congrArg some (restore paid used prior)

theorem nationwideWithdrawal (date gross : Nat) (pilot : Option Bool)
    (valid : validDate date = true) (after : 20241215 ≤ date)
    (positive : 0 < gross) (whole : gross * 3 % 100 = 0) :
    assess date pilot (some true) (.withdrawal (some gross)) = some (gross * 3 / 100) := by
  have fromJan := Nat.le_trans (by decide : 20240101 ≤ 20241215) after
  have afterStart := Nat.le_trans (by decide : 20221125 ≤ 20241215) after
  unfold assess taxCoverage access
  rw [valid, ite_eq_left fromJan, ite_eq_right (Nat.not_lt_of_ge afterStart), ite_eq_left after]
  change (if 0 < gross ∧ gross * 3 % 100 = 0 then some (gross * 3 / 100) else none) = _
  rw [ite_eq_left (And.intro positive whole)]

theorem pilotTaxStart :
    taxCoverage 20220101 (some true) = some true ∧
    taxCoverage 20220101 (some false) = some false := by decide
theorem beforeLaunch : access 20221124 (some true) = some false := by decide
theorem firstPilotDay :
    assess 20221125 (some true) (some true) (.contribution (some 750000) (some true) (some 0)) =
      some 750000 := by decide
theorem pilotWithdrawal :
    assess 20231231 (some true) (some true) (.withdrawal (some 200000)) = some 6000 := by decide
theorem outsidePilot : taxCoverage 20231231 (some false) = some false := by decide
theorem nationwideTaxStart :
    taxCoverage 20240101 (some false) = some true ∧
    access 20240101 (some false) = some false := by decide
theorem beforeExpansion :
    access 20241214 (some false) = some false ∧ access 20241214 (some true) = some true := by decide
theorem expansionDay :
    assess 20241215 (some false) (some true) (.contribution (some 1200000) (some true) (some 0)) =
      some 1200000 := by decide
theorem aboveCap :
    assess 20251231 none (some true) (.contribution (some 1200001) (some true) (some 0)) =
      none := by decide
theorem partlyUsed :
    assess 20251231 none (some true) (.contribution (some 1100000) (some true) (some 800000)) =
      some 300000 := by decide
theorem exhausted :
    assess 20261226 none (some true) (.contribution (some 600000) (some true) (some 600000)) =
      some 0 := by decide
theorem noVoucher :
    assess 20250630 none (some true) (.contribution (some 600000) (some false) (some 0)) =
      none := by decide
theorem uncappedReceipt :
    assess 20260101 none (some true) (.withdrawal (some 3000000)) = some 90000 := by decide
theorem unclearEligibility : assess 20251201 none none (.withdrawal (some 50000)) = none := by decide
theorem inconsistentClaim :
    assess 20261201 none (some true) (.contribution (some 500000) (some true) (some 500001)) =
      none := by decide
theorem unknownPilot : access 20241214 none = none := by decide
theorem fractionalTax : assess 20251231 none (some true) (.withdrawal (some 101)) = none := by decide
theorem badDate : assess 20250229 none (some true) (.withdrawal (some 10000)) = none := by decide
theorem outsideWindow : taxCoverage 20270101 none = none := by decide

end CN.PIT.Pension
