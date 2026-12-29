-- 居民综合所得更正，税款本金与滞纳金分开。金额均为人民币分。
namespace CN.PIT.Correction

-- 未办理须同时确认没有汇算收付。原申报差额仅供对照。
inductive History where
  | unfiled
  | filed (declared : Option Int) (paid refunded : Option Nat)

def reconcile (tax prepaid : Nat) (history : History) : Option Int :=
  match history with
  | .unfiled => some (Int.ofNat tax - Int.ofNat prepaid)
  | .filed _ paid refunded => do
    let p ← paid
    let r ← refunded
    if r ≤ prepaid + p then
      some (Int.ofNat tax - Int.ofNat prepaid - Int.ofNat p + Int.ofNat r)
    else none

def balance (year : Nat) (resident : Option Bool) (finalTax prepaid : Option Nat)
    (history : Option History) : Option Int := do
  if 2022 ≤ year ∧ year ≤ 2026 ∧ resident = some true then
    let t ← finalTax
    let a ← prepaid
    let h ← history
    reconcile t a h
  else none

-- YYYYMMDD，转换为公历日序，避免直接减日期整数。仅作计日辅助。
def serial (date : Nat) : Option Nat := do
  let y := date / 10000
  let m := date / 100 % 100
  let d := date % 100
  let leap := if y % 400 = 0 ∨ (y % 4 = 0 ∧ y % 100 ≠ 0) then 1 else 0
  let limit := if m = 2 then 28 + leap
    else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31
  if 1 ≤ y ∧ y ≤ 9999 ∧ 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ limit then
    let n := y - 1
    let before := if m ≤ 2 then (m - 1) * 31 else 59 + leap + (153 * (m - 3) + 2) / 5
    some (365 * n + n / 4 - n / 100 + n / 400 + before + d)
  else none

def overdueDays (deadline first paidOn : Nat) : Option Nat := do
  let a ← serial deadline
  let b ← serial first
  let c ← serial paidOn
  if b = a + 1 ∧ b ≤ c then some (c - a) else none

-- 仅用于同一笔、持续未清偿且本金恒定的已核实区间。小额凭证和非整分另核。
def exactFee (base days : Nat) : Option Nat :=
  let n := base * days * 5
  if n % 10000 = 0 ∧ 100 < n / 10000 then some (n / 10000) else none

def lateFee (year : Nat) (confirmed : Option Bool)
    (principal deadline first paidOn : Option Nat) : Option Nat := do
  if 2022 ≤ year ∧ year ≤ 2026 ∧ confirmed = some true then
    let b ← principal
    let a ← deadline
    let s ← first
    let p ← paidOn
    if 100 < b ∧ (year + 1) * 10000 + 630 ≤ a then
      let days ← overdueDays a s p
      exactFee b days
    else none
  else none

theorem unfiledBalance (year tax prepaid : Nat) (period : 2022 ≤ year ∧ year ≤ 2026) :
    balance year (some true) (some tax) (some prepaid) (some .unfiled) =
      some (Int.ofNat tax - Int.ofNat prepaid) := by
  unfold balance
  rw [ite_eq_left (And.intro period.left (And.intro period.right rfl))]
  rfl

theorem declarationIndependent (year : Nat) (resident : Option Bool)
    (tax prepaid paid refunded : Option Nat) (d e : Option Int) :
    balance year resident tax prepaid (some (.filed d paid refunded)) =
    balance year resident tax prepaid (some (.filed e paid refunded)) := by
  cases tax <;> cases prepaid <;> rfl

theorem clearedCash (tax prepaid paid refunded : Nat) (declared : Option Int)
    (valid : refunded ≤ prepaid + paid) :
    reconcile tax prepaid (.filed declared (some paid) (some refunded)) =
      some (Int.ofNat tax - Int.ofNat prepaid - Int.ofNat paid + Int.ofNat refunded) := by
  unfold reconcile
  exact ite_eq_left valid

theorem unknownRefund (tax prepaid : Nat) (declared : Option Int) (paid : Option Nat) :
    reconcile tax prepaid (.filed declared paid none) = none := by
  cases paid <;> rfl

theorem unknownPayment (tax prepaid : Nat) (declared : Option Int) (refunded : Option Nat) :
    reconcile tax prepaid (.filed declared none refunded) = none := by rfl

theorem excessRefund (tax prepaid paid refunded : Nat) (d : Option Int)
    (h : prepaid + paid < refunded) :
    reconcile tax prepaid (.filed d (some paid) (some refunded)) = none := by
  unfold reconcile
  exact ite_eq_right (Nat.not_le_of_lt h)

theorem feeNeedsConfirmation (year : Nat) (base due first paid : Option Nat) :
    lateFee year none base due first paid = none := by
  unfold lateFee
  exact ite_eq_right (fun h => nomatch h.right.right)

theorem fractionalFee (base days : Nat) (h : base * days * 5 % 10000 ≠ 0) :
    exactFee base days = none := by
  unfold exactFee
  exact ite_eq_right (fun pair => h pair.left)

-- 提示案例二只报告申请退税300元且未成功，不推定其他金额。
theorem failedRequest (tax prepaid paid : Nat) :
    reconcile tax prepaid (.filed (some (-30000)) (some paid) (some 0)) =
      some (Int.ofNat tax - Int.ofNat prepaid - Int.ofNat paid) := by
  rw [clearedCash tax prepaid paid 0 _ (Nat.zero_le _)]
  exact congrArg some (Int.add_zero _)

theorem returnedTooMuch :
    balance 2023 (some true) (some 900000) (some 1000000)
      (some (.filed (some (-200000)) (some 0) (some 200000))) = some 100000 := by decide

theorem noRefundYet :
    balance 2023 (some true) (some 900000) (some 1000000)
      (some (.filed (some (-200000)) (some 0) (some 0))) = some (-100000) := by decide

theorem partialPayment :
    balance 2025 (some true) (some 1200000) (some 1000000)
      (some (.filed (some 200000) (some 70000) (some 0))) = some 130000 := by decide

theorem paidTooMuch :
    balance 2024 (some true) (some 1100000) (some 1000000)
      (some (.filed (some 200000) (some 200000) (some 0))) = some (-100000) := by decide

theorem successiveChanges :
    balance 2024 (some true) (some 950000) (some 1000000)
      (some (.filed none (some 50000) (some 100000))) = some 0 := by decide

theorem earlierUnfiled :
    balance 2022 (some true) (some 950000) (some 1000000) (some .unfiled) = some (-50000) := by decide

theorem insufficientCaseFigures :
    balance 2023 (some true) none none (some (.filed none none none)) = none ∧
    lateFee 2023 (some true) none none none none = none := by decide

theorem historyUnknown :
    balance 2025 (some true) (some 1000000) (some 700000) none = none := by decide

theorem periodAndStatus :
    balance 2021 (some true) (some 1) (some 0) (some .unfiled) = none ∧
    balance 2027 (some true) (some 1) (some 0) (some .unfiled) = none ∧
    balance 2025 (some false) (some 1) (some 0) (some .unfiled) = none ∧
    balance 2025 none (some 1) (some 0) (some .unfiled) = none := by decide

theorem paidOnFirstDay :
    lateFee 2024 (some true) (some 1000000) (some 20250630) (some 20250701)
      (some 20250701) = some 500 := by decide

theorem leapWindow :
    overdueDays 20230630 20230701 20240301 = some 245 := by decide

theorem invalidDates :
    overdueDays 20250630 20250702 20250703 = none ∧
    overdueDays 20250630 20250701 20250630 = none ∧
    overdueDays 20250228 20250229 20250301 = none := by decide

theorem smallOrFractional :
    exactFee 200000 1 = none ∧ exactFee 1000001 1 = none := by decide

theorem tianjinArithmetic :
    overdueDays 20181115 20181116 20181127 = some 12 ∧
    2813794 * 12 * 5 = 16882 * 10000 + 7640 ∧ exactFee 2813794 12 = none := by decide
end CN.PIT.Correction
