-- 居民个人综合所得按年度申报大病医疗专项附加扣除，金额为人民币分。
namespace CN.PIT.Medical

inductive Claimant where
  | resident | foreignDeduction | foreignAllowance | nonresident | unknown

-- minor 的编号只用于区分同一家中的未成年子女，不存姓名和证件号。
inductive Relation where
  | myself | spouse | minor (index : Nat) | excluded | unknown

inductive Choice where
  | here | elsewhere | split | unknown

-- failed 限经核查、补证后仍不符合要求。暂时缺件用 pending。
inductive Evidence where
  | confirmed | pending | failed

-- 年度归属按医保系统记录。paid 是已核定目录内自付；bill 仅用于
-- 可完整分解为目录外、医保报销、目录内个人自付三项的结算记录。
inductive Expense where
  | paid (year personal : Nat)
  | bill (year total outside reimbursed : Nat)

structure Patient where
  relation : Relation
  choice : Choice
  evidence : Evidence
  expenses : Option (List Expense)

def personal (year : Nat) : Expense → Option Nat
  | .paid y amount => if y = year then some amount else none
  | .bill y total outside reimbursed =>
    if y = year ∧ outside + reimbursed ≤ total
    then some (total - (outside + reimbursed)) else none

def accumulate (year : Nat) : List Expense → Option Nat
  | [] => some 0
  | e :: es => do
    let x ← personal year e
    let xs ← accumulate year es
    return x + xs

-- 每位患者只减一次 15000 元，再各自封顶 80000 元。
def deductible (amount : Nat) : Nat :=
  if amount ≤ 1_500_000 then 0
  else if 9_500_000 ≤ amount then 8_000_000 else amount - 1_500_000

def amountFor (year : Nat) (p : Patient) : Option Nat :=
  match p.relation with
  | .unknown => none
  | .excluded => some 0
  | .myself | .spouse | .minor _ =>
    match p.choice with
    | .elsewhere => some 0
    | .split | .unknown => none
    | .here =>
      match p.evidence with
      | .failed => some 0
      | .pending => none
      | .confirmed => do
        let entries ← p.expenses
        let amount ← accumulate year entries
        return deductible amount

def patientKey : Relation → Option Nat
  | .myself => some 0
  | .spouse => some 1
  | .minor i => some (i + 2)
  | .unknown | .excluded => none

-- 同一患者必须先归并明细。防止按票重复起扣、重复封顶或由双方分别申报。
def combine (year : Nat) (seen : List Nat) : List Patient → Option Nat
  | [] => some 0
  | p :: ps => do
    let x ← amountFor year p
    let keys ← match patientKey p.relation with
      | none => some seen
      | some k => if seen.contains k then none else some (k :: seen)
    let xs ← combine year keys ps
    return x + xs

def annual (year : Nat) (claimant : Claimant) (data : Option (List Patient)) : Option Nat :=
  match claimant with
  | .resident | .foreignDeduction =>
    if 2022 ≤ year ∧ year ≤ 2027 then data.bind (combine year []) else none
  | .foreignAllowance | .nonresident | .unknown => none

theorem belowThreshold (amount : Nat) (low : amount ≤ 1_500_000) :
    deductible amount = 0 := by
  unfold deductible
  exact ite_eq_left low

theorem betweenLimits (amount : Nat) (lo : 1_500_000 < amount) (hi : amount < 9_500_000) :
    deductible amount = amount - 1_500_000 := by
  unfold deductible
  rw [ite_eq_right (Nat.not_le_of_lt lo), ite_eq_right (Nat.not_le_of_lt hi)]

theorem atOrAboveCap (amount : Nat) (hi : 9_500_000 ≤ amount) :
    deductible amount = 8_000_000 := by
  unfold deductible
  rw [ite_eq_right (Nat.not_le_of_lt (Nat.lt_of_lt_of_le (by decide : 1_500_000 < 9_500_000) hi)),
      ite_eq_left hi]

theorem individualCap (amount : Nat) : deductible amount ≤ 8_000_000 := by
  by_cases h : amount ≤ 1_500_000
  · rw [belowThreshold amount h]
    decide
  · by_cases k : 9_500_000 ≤ amount
    · rw [atOrAboveCap amount k]
      exact Nat.le_refl _
    · have hi := Nat.lt_of_not_le k
      rw [betweenLimits amount (Nat.lt_of_not_le h) hi]
      exact Nat.sub_le_sub_right (Nat.le_of_lt hi) 1_500_000

theorem onlyInCatalog (year total outside reimbursed : Nat) (ok : outside + reimbursed ≤ total) :
    personal year (.bill year total outside reimbursed) = some (total - (outside + reimbursed)) := by
  unfold personal
  exact ite_eq_left (And.intro rfl ok)

theorem yearMismatch (year other amount : Nat) (different : other ≠ year) :
    personal year (.paid other amount) = none := by
  unfold personal
  exact ite_eq_right different

theorem onePatientTwoBills (year a b : Nat) :
    amountFor year ⟨.myself, .here, .confirmed, some [.paid year a, .paid year b]⟩ =
      some (deductible (a + b)) := by
  have h (n : Nat) : personal year (.paid year n) = some n := ite_eq_left rfl
  have step (x : Nat) (xs : List Expense) : accumulate year (.paid year x :: xs) =
      (personal year (.paid year x) >>= fun n => accumulate year xs >>= fun m => some (n + m)) := rfl
  change (accumulate year [.paid year a, .paid year b] >>= fun x => some (deductible x)) = _
  rw [step, step, h, h]
  rfl

theorem coupleIndependent (a b : Nat) :
    annual 2025 .resident (some [
      ⟨.myself, .here, .confirmed, some [.paid 2025 a]⟩,
      ⟨.spouse, .here, .confirmed, some [.paid 2025 b]⟩]) =
      some (deductible a + deductible b) := by rfl

theorem twoCaps (a b : Nat) (ha : 9_500_000 ≤ a) (hb : 9_500_000 ≤ b) :
    annual 2025 .resident (some [
      ⟨.myself, .here, .confirmed, some [.paid 2025 a]⟩,
      ⟨.spouse, .here, .confirmed, some [.paid 2025 b]⟩]) = some 16_000_000 := by
  rw [coupleIndependent, atOrAboveCap a ha, atOrAboveCap b hb]

theorem childChoice (a b : Nat) :
    annual 2025 .resident (some [
      ⟨.minor 0, .here, .confirmed, some [.paid 2025 a]⟩,
      ⟨.minor 1, .elsewhere, .confirmed, some [.paid 2025 b]⟩]) =
      some (deductible a) := by rfl

theorem childCannotSplit (year k : Nat) (e : Evidence) (bills : Option (List Expense)) :
    amountFor year ⟨.minor k, .split, e, bills⟩ = none := by rfl

theorem pendingStopsTotal (a : Nat) :
    annual 2025 .resident (some [
      ⟨.myself, .here, .confirmed, some [.paid 2025 a]⟩,
      ⟨.spouse, .here, .pending, none⟩]) = none := by rfl

theorem nonresidentOutside (year : Nat) (data : Option (List Patient)) :
    annual year .nonresident data = none := by rfl

theorem foreignElection (year : Nat) (data : Option (List Patient)) :
    annual year .foreignDeduction data = annual year .resident data ∧
    annual year .foreignAllowance data = none := by exact ⟨rfl, rfl⟩

theorem shanghaiExample :
    annual 2025 .resident (some [
      ⟨.myself, .here, .confirmed, some [.paid 2025 6_000_000]⟩,
      ⟨.spouse, .here, .confirmed, some [.paid 2025 10_000_000]⟩]) = some 12_500_000 := by decide

theorem familyExample :
    annual 2026 .resident (some [
      ⟨.myself, .here, .confirmed, some [.bill 2026 5_000_000 1_000_000 2_000_000]⟩,
      ⟨.spouse, .elsewhere, .confirmed, some [.paid 2026 4_000_000]⟩,
      ⟨.minor 0, .here, .confirmed, some [.paid 2026 1_000_000, .paid 2026 2_000_000]⟩,
      ⟨.minor 1, .here, .confirmed, some [.paid 2026 12_000_000]⟩]) = some 10_000_000 := by decide

theorem separateThresholds :
    annual 2025 .resident (some [
      ⟨.myself, .here, .confirmed, some [.paid 2025 1_500_000]⟩,
      ⟨.spouse, .here, .confirmed, some [.paid 2025 1_500_000]⟩]) = some 0 := by decide

theorem oneFen :
    deductible 1_500_001 = 1 ∧ deductible 9_499_999 = 7_999_999 ∧
    deductible 9_500_000 = 8_000_000 := by decide

theorem duplicateChild :
    annual 2025 .resident (some [
      ⟨.minor 0, .here, .confirmed, some [.paid 2025 2_000_000]⟩,
      ⟨.minor 0, .elsewhere, .confirmed, some [.paid 2025 2_000_000]⟩]) = none := by decide

theorem badBill : personal 2025 (.bill 2025 1_000_000 300_000 700_001) = none := by decide

theorem deniedAfterReview (year : Nat) (bills : Option (List Expense)) :
    amountFor year ⟨.myself, .here, .failed, bills⟩ = some 0 := by rfl

theorem excludedRelation (year : Nat) (bills : Option (List Expense)) :
    amountFor year ⟨.excluded, .here, .confirmed, bills⟩ = some 0 := by rfl

theorem unknownOrEmpty :
    annual 2025 .resident none = none ∧ annual 2025 .resident (some []) = some 0 ∧
    annual 2025 .unknown (some []) = none := by decide

theorem years :
    annual 2021 .resident (some []) = none ∧ annual 2022 .resident (some []) = some 0 ∧
    annual 2027 .resident (some []) = some 0 ∧ annual 2028 .resident (some []) = none := by decide

end CN.PIT.Medical
