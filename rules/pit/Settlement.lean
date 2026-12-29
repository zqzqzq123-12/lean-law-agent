-- 居民个人境内综合所得的普通年度汇算。year 为取得所得年度，金额单位均为分。
-- 前提是已核定全年金额、所属年度和所得范围。分开保留差额和办理义务。
namespace CN.PIT

inductive Filing where
  | exemptBalance   -- 有正差额，按限额可免办
  | noDifference   -- 已依法预缴且税额相等，无需办理
  | refundDeclined -- 有负差额且不申请退税，无需办理
  | refundChoice   -- 有负差额，申请则需办理，不申请可不办
  | mustFile       -- 需要办理，退税仍须申请和审核
  | unknown        -- 仅能确定金额，办理义务还需核实
  deriving DecidableEq, Repr

-- 2023 年第 32 号公告。仅在正差额分支判断两个金额条件，另核预缴和漏报。
private def withinSettlementLimits (balance : Int) (annualIncome : Option Nat) : Option Bool :=
  if balance ≤ 40_000 then some true
  else annualIncome.map fun n => decide (n ≤ 12_000_000)

-- 第 57 号令第六、七条。omission 仅指第七条第三项列举的原因造成少报、未报。
def filingFor (balance : Int) (annualIncome : Option Nat)
    (lawfullyPrepaid withholdingOK omission requestRefund : Option Bool) : Filing :=
  if omission = some true then .mustFile
  else if 0 < balance then
    if lawfullyPrepaid = some false ∨ withholdingOK = some false then .mustFile
    else match withinSettlementLimits balance annualIncome with
      | some false => .mustFile
      | some true =>
          if lawfullyPrepaid = some true ∧ withholdingOK = some true ∧ omission = some false
          then .exemptBalance else .unknown
      | none => .unknown
  else if balance < 0 ∧ requestRefund = some true then .mustFile
  else if lawfullyPrepaid = some true ∧ omission = some false then
    if balance = 0 then .noDifference
    else if requestRefund = some false then .refundDeclined else .refundChoice
  else .unknown

-- 第三条。先拒绝超过减免前税额的减免输入，再用 Int 相减，避免截掉负差额。
def settlement (year : Nat) (resident : Option Bool)
    (beforeRelief relief prepaid annualIncome : Option Nat)
    (lawfullyPrepaid withholdingOK omission requestRefund : Option Bool) : Option (Int × Filing) :=
  if 2024 ≤ year ∧ year ≤ 2027 ∧ resident = some true then do
    let tax ← beforeRelief
    let cut ← relief
    let paid ← prepaid
    if cut ≤ tax then
      let balance := Int.ofNat tax - Int.ofNat cut - Int.ofNat paid
      some (balance, filingFor balance annualIncome lawfullyPrepaid withholdingOK omission requestRefund)
    else none
  else none

-- 任意有效年度及金额，申报状态、收入门槛和退税选择均不能改变差额。
theorem settlementKeepsBalance (year tax cut paid : Nat) (income : Option Nat)
    (lawful withheld missing request : Option Bool)
    (period : 2024 ≤ year ∧ year ≤ 2027) (valid : cut ≤ tax) :
    (settlement year (some true) (some tax) (some cut) (some paid) income
        lawful withheld missing request).map Prod.fst =
      some (Int.ofNat tax - Int.ofNat cut - Int.ofNat paid) := by
  unfold settlement
  rw [ite_eq_left (And.intro period.left (And.intro period.right rfl))]
  change (if cut ≤ tax then some _ else (none : Option (Int × Filing))).map Prod.fst = _
  rw [ite_eq_left valid]
  rfl

theorem omissionRequiresFiling (balance : Int) (income : Option Nat)
    (lawful withheld request : Option Bool) :
    filingFor balance income lawful withheld (some true) request = .mustFile := by rfl

theorem refundClaimRequiresFiling (balance : Int) (income : Option Nat)
    (lawful withheld missing : Option Bool) (overpaid : balance < 0) :
    filingFor balance income lawful withheld missing (some true) = .mustFile := by
  have notDue : ¬ 0 < balance := by
    cases balance with
    | ofNat n => exact False.elim (by contradiction)
    | negSucc n => intro h; contradiction
  unfold filingFor
  by_cases h : missing = some true
  · exact ite_eq_left h
  · rw [ite_eq_right h, ite_eq_right notDue,
        ite_eq_left (And.intro overpaid rfl)]

theorem lawfulSmallBalance (balance : Int) (income : Option Nat) (request : Option Bool)
    (due : 0 < balance) (small : balance ≤ 40_000) :
    filingFor balance income (some true) (some true) (some false) request = .exemptBalance := by
  unfold filingFor
  rw [ite_eq_right (by decide : ¬ ((some false : Option Bool) = some true)), ite_eq_left due]
  unfold withinSettlementLimits
  rw [ite_eq_left small]
  rfl

theorem lawfulLowIncome (balance : Int) (income : Nat) (request : Option Bool)
    (due : 0 < balance) (low : income ≤ 12_000_000) :
    filingFor balance (some income) (some true) (some true) (some false) request =
      .exemptBalance := by
  by_cases small : balance ≤ 40_000
  · exact lawfulSmallBalance balance (some income) request due small
  · have eligible : withinSettlementLimits balance (some income) = some true := by
      unfold withinSettlementLimits
      rw [ite_eq_right small]
      exact congrArg some (decide_eq_true low)
    unfold filingFor
    rw [ite_eq_right (by decide : ¬ ((some false : Option Bool) = some true)),
        ite_eq_left due, eligible]
    rfl

theorem overLimitsRequiresFiling (balance : Int) (income : Nat)
    (lawful withheld missing request : Option Bool)
    (due : 0 < balance) (large : ¬ balance ≤ 40_000) (high : ¬ income ≤ 12_000_000) :
    filingFor balance (some income) lawful withheld missing request = .mustFile := by
  have over : withinSettlementLimits balance (some income) = some false := by
    unfold withinSettlementLimits
    rw [ite_eq_right large]
    exact congrArg some (decide_eq_false high)
  unfold filingFor
  by_cases h : missing = some true
  · exact ite_eq_left h
  · rw [ite_eq_right h, ite_eq_left due, over]
    by_cases failure : lawful = some false ∨ withheld = some false
    · exact ite_eq_left failure
    · exact ite_eq_right failure

theorem withholdingFailureRequiresFiling (balance : Int) (income : Option Nat)
    (lawful missing request : Option Bool) (due : 0 < balance) :
    filingFor balance income lawful (some false) missing request = .mustFile := by
  unfold filingFor
  by_cases h : missing = some true
  · exact ite_eq_left h
  · rw [ite_eq_right h, ite_eq_left due, ite_eq_left (Or.inr rfl)]

-- 两个上限独立起作用。正例保留正差额，两个上限同时超出一分则必须办理。
theorem settlementIncomeLimit :
    settlement 2024 (some true) (some 100000) (some 0) (some 59999) (some 12000000)
      (some true) (some true) (some false) none = some (40001, .exemptBalance) := by decide
theorem settlementBalanceLimit :
    settlement 2027 (some true) (some 100000) (some 0) (some 60000) (some 12000001)
      (some true) (some true) (some false) none = some (40000, .exemptBalance) := by decide
theorem settlementOverBoth :
    settlement 2025 (some true) (some 100000) (some 0) (some 59999) (some 12000001)
      (some true) (some true) (some false) none = some (40001, .mustFile) := by decide
theorem settlementNotWithheld :
    settlement 2025 (some true) (some 100000) (some 0) (some 99999) (some 12000000)
      none (some false) (some false) none = some (1, .mustFile) := by decide
theorem settlementNoLawfulPrepayment :
    settlement 2026 (some true) (some 100000) (some 0) (some 99999) none
      (some false) none (some false) none = some (1, .mustFile) := by decide
theorem settlementOmissionDespiteRefund :
    settlement 2025 (some true) (some 100000) (some 5000) (some 95001) none
      none none (some true) (some false) = some (-1, .mustFile) := by decide
theorem settlementOmissionDespiteEquality :
    settlement 2026 (some true) (some 100000) (some 5000) (some 95000) none
      none none (some true) none = some (0, .mustFile) := by decide
theorem settlementEqual :
    settlement 2026 (some true) (some 100000) (some 5000) (some 95000) none
      (some true) (some true) (some false) none = some (0, .noDifference) := by decide
theorem settlementClaimed :
    settlement 2025 (some true) (some 100000) (some 5000) (some 95001) none
      none none none (some true) = some (-1, .mustFile) := by decide
theorem settlementDeclined :
    settlement 2025 (some true) (some 100000) (some 5000) (some 95001) none
      (some true) (some true) (some false) (some false) = some (-1, .refundDeclined) := by decide
theorem settlementUndecided :
    settlement 2025 (some true) (some 100000) (some 5000) (some 95001) none
      (some true) (some true) (some false) none = some (-1, .refundChoice) := by decide
theorem settlementUnknownOmission :
    settlement 2025 (some true) (some 100000) (some 0) (some 99999) none
      (some true) (some true) none none = some (1, .unknown) := by decide
theorem settlementUnknownWithholding :
    settlement 2025 (some true) (some 100000) (some 0) (some 99999) none
      (some true) none (some false) none = some (1, .unknown) := by decide
theorem settlementUnknownIncome :
    settlement 2025 (some true) (some 100000) (some 0) (some 59999) none
      (some true) (some true) (some false) none = some (40001, .unknown) := by decide
theorem settlementUnknownRelief :
    settlement 2025 (some true) (some 100000) none (some 100000) none
      (some true) (some true) (some false) none = none := by decide
theorem settlementInvalidRelief :
    settlement 2025 (some true) (some 100000) (some 100001) (some 100000) none
      (some true) (some true) (some false) none = none := by decide
theorem settlementBeforePeriod :
    settlement 2023 (some true) (some 0) (some 0) (some 0) none
      (some true) (some true) (some false) none = none := by decide
theorem settlementAfterPeriod :
    settlement 2028 (some true) (some 0) (some 0) (some 0) none
      (some true) (some true) (some false) none = none := by decide
theorem settlementNonresident :
    settlement 2025 (some false) (some 0) (some 0) (some 0) none
      (some true) (some true) (some false) none = none := by decide

end CN.PIT
