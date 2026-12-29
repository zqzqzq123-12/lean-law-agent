-- 换购住房退税后的资格变化。按同一纳税人、同一次已核退税计算，金额均为分。
namespace CN.Ind.RepurchaseReturn

inductive Change where
  | released | revoked | voidContract | otherConfirmed
  | filingCancelled | noChange | unclear
  deriving Repr, DecidableEq

structure Facts where
  inScope : Option Bool := none
  bought : Option Nat := none
  change : Change := .unclear
  lost : Option Bool := none
  occurred : Option Nat := none
  received : Option Nat := none
  receivedOn : Option Nat := none
  returned : Option Nat := none
  verifiedDeadline : Option Nat := none
  asOf : Option Nat := none

inductive Timing where
  | unverified | throughDeadline | pastDeadline | settled
  deriving Repr, DecidableEq

inductive Result where
  | outside | unknown | invalid | noTrigger | nothingReceived
  | receiptUnknown (nominal verified : Option Nat)
  | due (principal remaining nominal verified : Option Nat) (timing : Timing)
  deriving Repr, DecidableEq

-- 仅有网签撤销记录时，不可把备案变化直接认定为合同撤销。
-- 如已另核属于第七条的其他事由，输入 otherConfirmed 并独立核实因果关系。
def trigger (change : Change) (lost : Option Bool) : Option Bool :=
  match change with
  | .released => lost
  | .revoked => lost
  | .voidContract => lost
  | .otherConfirmed => lost
  | .filingCancelled => if lost = some false then some false else none
  | .noChange => some false
  | .unclear => if lost = some false then some false else none

def validDate (date : Nat) : Bool :=
  let year := date / 10000
  let month := date / 100 % 100
  let day := date % 100
  let last := if month = 2 then
                if year % 400 = 0 ∨ (year % 4 = 0 ∧ year % 100 ≠ 0) then 29 else 28
              else if month = 4 ∨ month = 6 ∨ month = 9 ∨ month = 11 then 30 else 31
  decide (1000 ≤ year ∧ year ≤ 9999 ∧ 1 ≤ month ∧ month ≤ 12 ∧ 1 ≤ day ∧ day ≤ last)

-- 只对已核定的发生日计算次月十五日。绝不按发生日加十五天计算。
def next15 (year month : Nat) : Nat :=
  if month = 12 then (year + 1) * 10000 + 115
  else year * 10000 + (month + 1) * 100 + 15

def nominalDate (eventDate : Nat) : Nat :=
  next15 (eventDate / 10000) (eventDate / 100 % 100)

private def malformed (day : Option Nat) : Bool :=
  day.any fun d => !validDate d

private def lessThan (a b : Option Nat) : Bool :=
  a.any fun x => b.any fun y => decide (x < y)

-- 已缴回金额只有取得凭证并归属本笔本金后才可抵减，未知不能置零。
def balance (received returned : Nat) : Option Nat :=
  if returned ≤ received then some (received - returned) else none

def timing (remaining verified asOf : Option Nat) : Timing :=
  if remaining = some 0 then .settled
  else if remaining = none ∨ verified = none ∨ asOf = none then .unverified
  else if lessThan verified asOf then .pastDeadline else .throughDeadline

private def obligation (f : Facts) : Result :=
  let remaining := f.received.bind fun r => f.returned.bind (balance r)
  let nominal := f.occurred.map nominalDate
  if lessThan f.verifiedDeadline nominal then .outside
  else if f.received = none then .receiptUnknown nominal f.verifiedDeadline
  else .due f.received remaining nominal f.verifiedDeadline
    (timing remaining f.verifiedDeadline f.asOf)

def assess (f : Facts) : Result :=
  if f.inScope = some false then .outside
  else if f.inScope = none ∨ f.bought = none then .unknown
  else if malformed f.bought || malformed f.occurred || malformed f.receivedOn ||
          malformed f.verifiedDeadline || malformed f.asOf then .invalid
  else if f.bought.getD 0 < 20221001 ∨ 20271231 < f.bought.getD 0 then .outside
  else if lessThan f.receivedOn f.bought || lessThan f.occurred f.bought ||
          lessThan f.asOf f.bought || lessThan f.asOf f.occurred || lessThan f.asOf f.receivedOn ||
          lessThan f.received f.returned then .invalid
  else if f.received = some 0 ∧ f.receivedOn ≠ none then .invalid
  else if f.received = some 0 then .nothingReceived
  else if lessThan f.occurred f.receivedOn then .outside
  else match trigger f.change f.lost with
    | none => .unknown
    | some false => .noTrigger
    | some true => obligation f

-- 主管机关已入账本金与剩余本金之和恰等于本笔实际收到的退税。
theorem balanceConserved (received returned : Nat) (ok : returned ≤ received) :
    (balance received returned).map (fun n => n + returned) = some received := by
  unfold balance
  rw [ite_eq_left ok]
  change some (received - returned + returned) = some received
  apply congrArg some
  induction returned generalizing received with
  | zero => rfl
  | succ n ih =>
    cases received with
    | zero => exact False.elim (Nat.not_succ_le_zero _ ok)
    | succ r =>
      rw [Nat.succ_sub_succ_eq_sub, Nat.add_succ, ih r (Nat.le_of_succ_le_succ ok)]

theorem balanceCapped (r p n : Nat) (computed : balance r p = some n) : n ≤ r := by
  unfold balance at computed
  by_cases ok : p ≤ r
  · rw [ite_eq_left ok] at computed
    rw [← Option.some.inj computed]
    exact Nat.sub_le _ _
  · rw [ite_eq_right ok] at computed
    contradiction

theorem paidInFull (r : Nat) : balance r r = some 0 := by
  unfold balance
  rw [ite_eq_left (Nat.le_refl r), Nat.sub_self]

theorem excessNotSettled (r p : Nat) (h : r < p) : balance r p = none := by
  exact ite_eq_right (Nat.not_le_of_lt h)

theorem cancellationNeedsLoss (x : Option Bool) :
    trigger .released x = x ∧ trigger .revoked x = x ∧ trigger .voidContract x = x :=
  ⟨rfl, rfl, rfl⟩

theorem filingAloneInsufficient (x : Option Bool) :
    trigger .filingCancelled x ≠ some true := by
  cases x with
  | none => decide
  | some b => cases b <;> decide

theorem noLossNoTrigger (c : Change) : trigger c (some false) = some false := by
  cases c <;> rfl

theorem decemberRollover (year : Nat) : next15 year 12 = (year + 1) * 10000 + 115 := rfl

theorem ordinaryMonth (year month : Nat) (h : month < 12) :
    next15 year month = year * 10000 + (month + 1) * 100 + 15 := by
  exact ite_eq_right (Nat.ne_of_lt h)

theorem noCalendarNoLateFinding (remaining asOf : Option Nat) :
    timing remaining none asOf ≠ .pastDeadline := by
  unfold timing
  by_cases paid : remaining = some 0
  · rw [ite_eq_left paid]
    decide
  · rw [ite_eq_right paid, ite_eq_left (Or.inr (Or.inl rfl))]
    decide

theorem deadlineInclusive (rest day : Nat) :
    timing (some (rest + 1)) (some day) (some day) = .throughDeadline := by
  change (if decide (day < day) then Timing.pastDeadline else Timing.throughDeadline) = _
  rw [decide_eq_false (Nat.lt_irrefl day)]
  rfl

theorem pastWithBalance (rest day now : Nat) (late : day < now) :
    timing (some (rest + 1)) (some day) (some now) = .pastDeadline := by
  change (if decide (day < now) then Timing.pastDeadline else Timing.throughDeadline) = _
  rw [decide_eq_true late]
  rfl

theorem settledHasNoBalance (day now : Option Nat) :
    timing (some 0) day now = .settled := rfl

-- 以下均为独立合成场景，日期调整仅是已另核的假设。
private def exampleFacts : Facts := {
  inScope := some true, bought := some 20260303, change := .released, lost := some true,
  occurred := some 20260720, received := some 1800000, returned := some 0 }

theorem eventMonthNotReceiptMonth :
    assess { exampleFacts with receivedOn := some 20260401 } =
      .due (some 1800000) (some 1800000) (some 20260815) none .unverified := by decide
theorem filingNotContract :
    assess { exampleFacts with change := .filingCancelled, lost := none } = .unknown ∧
    assess { exampleFacts with change := .revoked } =
      .due (some 1800000) (some 1800000) (some 20260815) none .unverified := by decide
theorem contractWithNoLoss :
    assess { exampleFacts with lost := some false } = .noTrigger := by decide
theorem missingReceipt :
    assess { exampleFacts with received := none } =
      .receiptUnknown (some 20260815) none := by decide
theorem noCreditYet :
    assess { exampleFacts with received := some 0 } = .nothingReceived := by decide
theorem missingPayment :
    assess { exampleFacts with returned := none } =
      .due (some 1800000) none (some 20260815) none .unverified := by decide
theorem partialPayment :
    assess { exampleFacts with returned := some 1000000 } =
      .due (some 1800000) (some 800000) (some 20260815) none .unverified := by decide
theorem noEventDate :
    assess { exampleFacts with occurred := none } =
      .due (some 1800000) (some 1800000) none none .unverified := by decide
theorem adjustmentChangesStatus :
    timing (some 1) (some 20260815) (some 20260816) = .pastDeadline ∧
    timing (some 1) (some 20260817) (some 20260816) = .throughDeadline := by decide
theorem crossYearRepayment :
    assess { exampleFacts with bought := some 20271201, occurred := some 20271231 } =
      .due (some 1800000) (some 1800000) (some 20280115) none .unverified := by decide
theorem beforeCreditReview :
    assess { exampleFacts with receivedOn := some 20260721 } = .outside := by decide

end CN.Ind.RepurchaseReturn
