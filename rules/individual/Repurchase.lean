-- 同一纳税人一卖一买。金额为分，份额为分数。日期须先按税种核定。
namespace CN.Ind.Repurchase

structure Facts where
  inScope : Option Bool := none
  sold : Option Nat := none
  bought : Option Nat := none
  boundaryOK : Option Bool := none
  sameCity : Option Bool := none
  owner : Option Bool := none
  formalities : Option Bool := none
  evidence : Option Bool := none
  pricesVerified : Option Bool := none
  saleNet : Option Nat := none
  buyNet : Option Nat := none
  saleShare : Option (Nat × Nat) := none
  buyShare : Option (Nat × Nat) := none
  paid : Option Nat := none

inductive Result where
  | outside | invalid | unknown | ineligible | pending
  | amount (fen : Nat)
  | fraction (numerator denominator : Nat)
  deriving Repr, DecidableEq

def validDate (date : Nat) : Bool :=
  let y := date / 10000
  let m := date / 100 % 100
  let d := date % 100
  let last := if m = 2 then
                if y % 400 = 0 ∨ (y % 4 = 0 ∧ y % 100 ≠ 0) then 29 else 28
              else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31
  decide (1000 ≤ y ∧ y ≤ 9999 ∧ 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ last)

-- 同日及恰逢周年的情形交由经核实的期限判断处理，不能仅凭年份或固定365天推算。
def withinYear (sold bought : Nat) (boundaryOK : Option Bool) : Option Bool :=
  let anniversary := if sold % 10000 = 229 then sold + 9999 else sold + 10000
  if bought < sold ∨ anniversary < bought then some false
  else if bought = sold ∨ bought = anniversary then boundaryOK
  else some true

-- x 为卖出权益，y 为买入权益。两者已通分，保留比例直至最后一步。
def numerator (x y paid : Nat) : Nat := paid * (if x ≤ y then x else y)

def refund (x y paid : Nat) : Result :=
  if x = 0 ∨ y = 0 then .invalid
  else if x ≤ y then .amount paid
  else if numerator x y paid % x = 0 then .amount (numerator x y paid / x)
  else .fraction (numerator x y paid) x

def byShare (sale buy paid : Nat) (s b : Nat × Nat) : Result :=
  if sale = 0 ∨ buy = 0 ∨ s.1 = 0 ∨ s.1 > s.2 ∨ b.1 = 0 ∨ b.1 > b.2 then .invalid
  else refund (sale * s.1 * b.2) (buy * b.1 * s.2) paid

private def compute (f : Facts) : Option Result := do
  let sale ← f.saleNet
  let buy ← f.buyNet
  let paid ← f.paid
  let s ← f.saleShare
  let b ← f.buyShare
  return byShare sale buy paid s b

def assess (f : Facts) : Result :=
  if f.inScope = some false then .outside
  else if f.inScope = none then .unknown
  else if f.sameCity = some false ∨ f.owner = some false then .ineligible
  else if f.sold = none ∨ f.bought = none then .unknown
  else
    let sold := f.sold.getD 0
    let bought := f.bought.getD 0
    if validDate sold = false ∨ validDate bought = false then .invalid
    else if sold < 20221001 ∨ sold > 20271231 ∨ bought < 20221001 ∨ bought > 20271231 then .outside
    else if withinYear sold bought f.boundaryOK = some false then .ineligible
    else if withinYear sold bought f.boundaryOK = none ∨ f.sameCity = none ∨ f.owner = none then .unknown
    else if f.formalities = some false ∨ f.evidence = some false then .pending
    else if f.formalities = none ∨ f.evidence = none ∨ f.pricesVerified ≠ some true then .unknown
    else (compute f).getD .unknown

-- 分母为 x，逐项交叉相乘验证上限，避免舍入掩盖超额。
theorem refundCap (x y paid : Nat) : numerator x y paid ≤ paid * x := by
  unfold numerator
  by_cases h : x ≤ y
  · rw [ite_eq_left h]
    exact Nat.le_refl _
  · rw [ite_eq_right h]
    exact Nat.mul_le_mul_left paid (Nat.le_of_not_le h)

theorem fullAtOrAbove (x y paid : Nat) (positive : 0 < x) (higher : x ≤ y) :
    refund x y paid = .amount paid := by
  have ok : ¬ (x = 0 ∨ y = 0) := by
    intro h
    cases h with
    | inl hx => exact Nat.ne_of_gt positive hx
    | inr hy => exact Nat.ne_of_gt (Nat.lt_of_lt_of_le positive higher) hy
  unfold refund
  rw [ite_eq_right ok, ite_eq_left higher]

theorem lowerProportional (x y paid : Nat) (lower : y < x) :
    numerator x y paid = paid * y := by
  unfold numerator
  rw [ite_eq_right (Nat.not_le_of_lt lower)]

theorem morePurchaseNoLess (x y z paid : Nat) (h : y ≤ z) :
    numerator x y paid ≤ numerator x z paid := by
  apply Nat.mul_le_mul_left
  by_cases a : x ≤ y
  · rw [ite_eq_left a, ite_eq_left (Nat.le_trans a h)]
    exact Nat.le_refl _
  · rw [ite_eq_right a]
    by_cases b : x ≤ z
    · rw [ite_eq_left b]
      exact Nat.le_of_not_le a
    · rw [ite_eq_right b]
      exact h

theorem zeroPaid (x y : Nat) : numerator x y 0 = 0 := Nat.zero_mul _
theorem noOtherCity (f : Facts) :
    assess { f with inScope := some true, sameCity := some false } = .ineligible := by rfl
theorem noOtherOwner (f : Facts) :
    assess { f with inScope := some true, sameCity := some true, owner := some false } =
      .ineligible := by rfl
theorem buyBeforeSale (s b : Nat) (edge : Option Bool) (h : b < s) :
    withinYear s b edge = some false := by
  unfold withinYear
  exact ite_eq_left (Or.inl h)

-- 税务总局解读例2、例3，只重放金额和份额，不为例中未给出的日期赋值。
theorem officialFull :
    byShare 240000000 300000000 4000000 (1,1) (1,1) = .amount 4000000 := by decide
theorem officialLower :
    byShare 240000000 150000000 4000000 (1,1) (1,1) = .amount 2500000 := by decide
theorem officialHalf :
    byShare 200000000 150000000 2000000 (1,2) (1,1) = .amount 2000000 := by decide
theorem officialBoth :
    byShare 200000000 200000000 2000000 (1,2) (2,5) = .amount 1600000 := by decide

-- 以下为合成数据，仅核对制度衔接和证据状态。
private def sample : Facts := {
  inScope := some true, sold := some 20251231, bought := some 20260101,
  sameCity := some true, owner := some true, formalities := some true,
  evidence := some true, pricesVerified := some true, saleNet := some 180000000,
  buyNet := some 120000000, paid := some 3000000, saleShare := some (1,1), buyShare := some (1,1) }

theorem continued : assess sample = .amount 2000000 := by decide
theorem lastDay : assess { sample with sold := some 20270101, bought := some 20271231 } =
    .amount 2000000 := by decide
theorem expired : assess { sample with sold := some 20270102, bought := some 20280101 } =
    .outside := by decide
theorem late : assess { sample with sold := some 20260101, bought := some 20270102 } =
    .ineligible := by decide
theorem missingEvidence : assess { sample with evidence := none } = .unknown := by decide
theorem papersPending : assess { sample with formalities := some false } = .pending := by decide
theorem grossUnverified : assess { sample with pricesVerified := some false } = .unknown := by decide
theorem badShare : byShare 200000000 150000000 2000000 (1,0) (1,1) = .invalid := by decide
theorem preciseFraction : refund 3 2 1 = .fraction 2 3 := by decide

end CN.Ind.Repurchase
