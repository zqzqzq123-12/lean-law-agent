-- 仅计算常规单次预扣。金额输入和最终税款均为人民币分，税基和税额在中间步骤保留额外精度。
namespace CN.PIT.Withholding

inductive Kind where
  | labor
  | writing
  | royalty
  | platformLabor
  | commission
  | studentCumulative
  | special

-- 由外部确认是完整的一项一次性收入，或同一项目的一个月完整收入。
inductive Batch where
  | once (gross : Nat)
  | month (parts : List Nat)

def grossOf : Batch → Option Nat
  | .once n => if n = 0 then none else some n
  | .month parts => if parts.isEmpty || parts.contains 0 then none else some parts.sum

-- 单位均为百分之一分。先减费用，稿酬再减计。
def net100 (gross : Nat) : Nat :=
  if gross ≤ 400000 then (gross - 80000) * 100 else gross * 80

-- 输入百分之一分，输出万分之一分。速算扣除数为 0、2000、7000 元。
def labor10000 (base : Nat) : Nat :=
  if base ≤ 200000000 then base * 20
  else if base ≤ 500000000 then base * 30 - 2000000000
  else base * 40 - 7000000000

def exactTax (tax : Nat) : Option Nat :=
  if tax % 10000 = 0 then some (tax / 10000) else none

def assess (period : Nat) (resident regular : Option Bool)
    (kind : Option Kind) (batch : Option Batch) : Option Nat := do
  if period < 201901 ∨ period > 999912 ∨ period % 100 = 0 ∨ period % 100 > 12 then none
  else if resident = some true ∧ regular = some true then
    let k ← kind
    let b ← batch
    let gross ← grossOf b
    let net := net100 gross
    match k with
    | .labor => exactTax (labor10000 net)
    | .writing => exactTax (net * 70 / 100 * 20)
    | .royalty => exactTax (net * 20)
    | .platformLabor => if period < 202510 then exactTax (labor10000 net) else none
    | .commission => none
    | .studentCumulative => none
    | .special => none
  else none

theorem smallFee (g : Nat) (h : g ≤ 400000) :
    net100 g = (g - 80000) * 100 := by
  unfold net100
  exact ite_eq_left h

theorem largeFee (g : Nat) (h : 400000 < g) :
    net100 g = g * 80 := by
  unfold net100
  exact ite_eq_right (Nat.not_le_of_lt h)

theorem firstBand (b : Nat) (h : b ≤ 200000000) :
    labor10000 b = b * 20 := by
  unfold labor10000
  exact ite_eq_left h

theorem middleBand (b : Nat) (lo : 200000000 < b) (hi : b ≤ 500000000) :
    labor10000 b = b * 30 - 2000000000 := by
  unfold labor10000
  rw [ite_eq_right (Nat.not_le_of_lt lo)]
  exact ite_eq_left hi

theorem highBand (b : Nat) (h : 500000000 < b) :
    labor10000 b = b * 40 - 7000000000 := by
  unfold labor10000
  rw [ite_eq_right (Nat.not_le_of_lt (Nat.lt_of_le_of_lt (by decide : 200000000 ≤ 500000000) h))]
  exact ite_eq_right (Nat.not_le_of_lt h)

theorem atFee :
    assess 201901 (some true) (some true) (some .royalty) (some (.once 80000)) = some 0 := by decide

theorem atFourThousand :
    assess 202601 (some true) (some true) (some .writing) (some (.once 400000)) = some 44800 := by decide

theorem aboveFourThousand :
    assess 202601 (some true) (some true) (some .royalty) (some (.once 500000)) = some 80000 := by decide

theorem writingLarge :
    assess 202601 (some true) (some true) (some .writing) (some (.once 1000000)) = some 112000 := by decide

theorem atFirstLimit :
    assess 202601 (some true) (some true) (some .labor) (some (.once 2500000)) = some 400000 := by decide

theorem atSecondLimit :
    assess 202601 (some true) (some true) (some .labor) (some (.once 6250000)) = some 1300000 := by decide

theorem aboveSecondLimit :
    assess 202601 (some true) (some true) (some .labor) (some (.once 7000000)) = some 1540000 := by decide

theorem monthTogether :
    assess 202601 (some true) (some true) (some .labor) (some (.month [150000, 150000])) = some 44000 := by decide

theorem onePayment :
    assess 202601 (some true) (some true) (some .labor) (some (.once 150000)) = some 14000 := by decide

theorem beforePlatformChange :
    assess 202509 (some true) (some true) (some .platformLabor) (some (.once 300000)) = some 44000 := by decide

theorem platformStart :
    assess 202510 (some true) (some true) (some .platformLabor) (some (.once 300000)) = none := by decide

theorem excludedCommission :
    assess 202601 (some true) (some true) (some .commission) (some (.once 400000)) = none := by decide

theorem studentChoice :
    assess 202007 (some true) (some true) (some .studentCumulative) (some (.once 300000)) = none := by decide

theorem nonresident :
    assess 202601 (some false) (some true) (some .labor) (some (.once 100000)) = none := by decide

theorem unknownRegular :
    assess 202601 (some true) none (some .labor) (some (.once 100000)) = none := by decide

theorem missingKind :
    assess 202601 (some true) (some true) none (some (.once 100000)) = none := by decide

theorem emptyMonth :
    assess 202601 (some true) (some true) (some .labor) (some (.month [])) = none := by decide

theorem fractionalFen :
    assess 202601 (some true) (some true) (some .writing) (some (.once 80001)) = none := by decide

theorem beforeStart :
    assess 201812 (some true) (some true) (some .labor) (some (.once 100000)) = none := by decide

theorem badPeriod :
    assess 202613 (some true) (some true) (some .royalty) (some (.once 100000)) = none := by decide

end CN.PIT.Withholding
