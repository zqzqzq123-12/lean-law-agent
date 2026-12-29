-- 同一居民个人、同一适格平台企业、同一纳税年度。输入和对外税款均为人民币分。
namespace CN.PIT.Platform

inductive Month where
  | gap
  | basic (parts : List Nat)
  | adjusted (parts : List Nat) (exempt other relief : Option Nat)

structure Segment where
  count : Nat
  gross : Nat
  exempt : Nat
  other : Nat
  relief : Nat
  deriving DecidableEq, Repr

def emptySegment : Segment := ⟨0, 0, 0, 0, 0⟩

-- 一个月有多笔时先在本平台合计，减除费用的月份数只增加一。
def addMonth (s : Segment) (parts : List Nat) (exempt other relief : Nat) : Option Segment :=
  if parts.isEmpty || parts.contains 0 || decide (parts.sum < exempt) then none
  else some ⟨s.count + 1, s.gross + parts.sum, s.exempt + exempt, s.other + other, s.relief + relief⟩

def advance (s : Segment) : Option Month → Option Segment
  | none => none
  | some .gap => some emptySegment
  | some (.basic parts) => addMonth s parts 0 0 0
  | some (.adjusted parts exempt other relief) => do
    let e ← exempt
    let d ← other
    let r ← relief
    addMonth s parts e d r

-- 税基单位为百分之一分，累计费用为收入的20%。Nat 减法在零处截断。
def base100 (s : Segment) : Nat :=
  s.gross * 80 - (s.exempt + s.count * 500000 + s.other) * 100

-- 预扣率表一。输入百分之一分，输出万分之一分，速算扣除数自元换算。
def tax10000 (b : Nat) : Nat :=
  if b ≤ 360000000 then b * 3
  else if b ≤ 1440000000 then b * 10 - 2520 * 1000000
  else if b ≤ 3000000000 then b * 20 - 16920 * 1000000
  else if b ≤ 4200000000 then b * 25 - 31920 * 1000000
  else if b ≤ 6600000000 then b * 30 - 52920 * 1000000
  else if b ≤ 9600000000 then b * 35 - 85920 * 1000000
  else b * 45 - 181920 * 1000000

def payable (s : Segment) (paid : Nat) : Option Nat :=
  if tax10000 (base100 s) ≤ (s.relief + paid) * 10000 then some 0
  else
    let diff := tax10000 (base100 s) - (s.relief + paid) * 10000
    if diff % 10000 = 0 then some (diff / 10000) else none

-- months 按时间正序，截止 period。首月为本年首月、首次取得或断档后重新累计的已核起点。
def inScope (period : Nat) (eligible complete : Option Bool) (len : Nat) : Bool :=
  decide (eligible = some true ∧ complete = some true ∧
    202510 ≤ period ∧ period ≤ 999912 ∧ 1 ≤ len ∧ len ≤ period % 100 ∧
    period % 100 ≤ 12 ∧ 202510 + len ≤ period + 1)

-- 本期申报。paid 指本连续段内本月以前实际已预扣额，非推算值。
def assess (period : Nat) (eligible complete : Option Bool)
    (months : List (Option Month)) (paid : Option Nat) : Option Nat := do
  if inScope period eligible complete months.length then
    let s ← months.foldlM advance emptySegment
    let p ← paid
    if s.count ≤ 1 ∧ p ≠ 0 then none else payable s p
  else none

-- 仅供情景重放。假定前期均足额扣缴，断收清空本段累计已缴，不抵减下一段。
def replay (s : Segment) (paid : Nat) : List (Option Month) → Option (List Nat)
  | [] => some []
  | m :: ms => do
    let t ← advance s m
    let prior := if t.count = 0 then 0 else paid
    let due ← payable t prior
    let rest ← replay t (prior + due) ms
    return due :: rest

def simulate (period : Nat) (eligible complete : Option Bool)
    (months : List (Option Month)) : Option (List Nat) :=
  if inScope period eligible complete months.length then replay emptySegment 0 months
  else none

theorem gapResets (s : Segment) : advance s (some .gap) = some emptySegment := by rfl
theorem missingNotGap (s : Segment) : advance s none = none := by rfl
theorem monthlyAllowance (n gross : Nat) :
    base100 ⟨n, gross, 0, 0, 0⟩ = gross * 80 - n * 500000 * 100 := by
  unfold base100
  dsimp only
  rw [Nat.zero_add, Nat.add_zero]
theorem firstBand (b : Nat) (h : b ≤ 360000000) :
    tax10000 b = b * 3 := by
  unfold tax10000
  exact ite_eq_left h
theorem noNegativePayment (s : Segment) (p : Nat)
    (h : tax10000 (base100 s) ≤ (s.relief + p) * 10000) :
    payable s p = some 0 := by
  unfold payable
  exact ite_eq_left h

theorem officialSequence :
    simulate 202612 (some true) (some true)
      [some (.basic [700000]), some (.basic [750000]), some .gap, some .gap,
       some (.basic [720000]), some (.basic [600000]), some (.basic [800000])] =
      some [1800, 3000, 0, 0, 2280, 0, 3600] := by decide

theorem negativeMonth :
    assess 202611 (some true) (some true) [some (.basic [720000]), some (.basic [600000])] (some 2280) = some 0 := by decide

theorem laterRecovery :
    assess 202612 (some true) (some true) [some (.basic [720000]), some (.basic [600000]), some (.basic [800000])] (some 2280) = some 3600 := by decide

theorem paidAsRecorded :
    assess 202612 (some true) (some true) [some (.basic [720000]), some (.basic [600000]), some (.basic [800000])] (some 2000) = some 3880 := by decide

theorem multiplePayments :
    assess 202601 (some true) (some true) [some (.basic [400000, 300000])] (some 0) = some 1800 := by decide

theorem withItems :
    assess 202601 (some true) (some true) [some (.adjusted [1000000] (some 100000) (some 50000) (some 1000))] (some 0) = some 3500 := by decide

theorem threshold :
    assess 202510 (some true) (some true) [some (.basic [625000])] (some 0) = some 0 := by decide

theorem firstUpper :
    assess 202601 (some true) (some true) [some (.basic [5125000])] (some 0) = some 108000 := by decide

theorem secondBand :
    assess 202601 (some true) (some true) [some (.basic [5625000])] (some 0) = some 148000 := by decide

theorem highestBand :
    assess 202601 (some true) (some true) [some (.basic [125625000])] (some 0) = some 26808000 := by decide

theorem freshStart :
    assess 202603 (some true) (some true) [some (.basic [900000]), some .gap, some (.basic [750000])] (some 0) = some 3000 := by decide

theorem priorSegmentCredit :
    assess 202603 (some true) (some true) [some (.basic [900000]), some .gap, some (.basic [750000])] (some 6600) = none := by decide

theorem periodBeforeStart :
    assess 202509 (some true) (some true) [some (.basic [700000])] (some 0) = none := by decide

theorem crossEffectiveDate :
    assess 202510 (some true) (some true) [some (.basic [700000]), some (.basic [750000])] (some 1800) = none := by decide

theorem crossYear :
    assess 202601 (some true) (some true) [some (.basic [700000]), some (.basic [750000])] (some 1800) = none := by decide

theorem badDate :
    assess 202613 (some true) (some true) [some (.basic [700000])] (some 0) = none := by decide

theorem notEligible :
    assess 202601 (some false) (some true) [some (.basic [700000])] (some 0) = none := by decide

theorem unknownOrigin :
    assess 202605 (some true) none [some (.basic [700000])] (some 0) = none := by decide

theorem unknownMonth :
    assess 202603 (some true) (some true) [some (.basic [700000]), none, some (.basic [700000])] (some 0) = none := by decide

theorem missingPaid :
    assess 202607 (some true) (some true) [some (.basic [700000]), some (.basic [750000])] none = none := by decide

theorem missingItems :
    assess 202601 (some true) (some true) [some (.adjusted [1000000] (some 0) none (some 0))] (some 0) = none := by decide

theorem emptyPayments :
    assess 202601 (some true) (some true) [some (.basic [])] (some 0) = none := by decide

theorem excessExemption :
    assess 202601 (some true) (some true) [some (.adjusted [1000000] (some 1000001) (some 0) (some 0))] (some 0) = none := by decide

theorem fractionalTax :
    assess 202601 (some true) (some true) [some (.basic [700001])] (some 0) = none := by decide

end CN.PIT.Platform
