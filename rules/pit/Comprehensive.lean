-- 中国居民个人单一纳税年度的普通综合所得。输入、对外结果均为人民币分。
-- 调用前核定年份、居民身份、四类应并入金额及扣除。未知不得填零。
namespace CN.PIT.Comprehensive

-- 四类折算前收入合计。不同申报门槛所指的收入范围须另行核定。
def grossIncome (salary labor manuscript license : Nat) : Nat :=
  salary + labor + manuscript + license

-- 内部用百分之一分表示。不能整除就停止，避免默认舍入或跨项抵销尾数。
def exactFen (hundredths : Nat) : Option Nat :=
  if hundredths % 100 = 0 then some (hundredths / 100) else none

-- 第六条。稿酬的 80% × 70% 合并为 56%，不使用按次预扣的 800 元费用。
def incomeAmount (salary labor manuscript license : Nat) : Option Nat := do
  let l ← exactFen (labor * 80)
  let m ← exactFen (manuscript * 56)
  let r ← exactFen (license * 80)
  return salary + l + m + r

def taxable (amount extraDeductions : Nat) : Nat :=
  amount - 6_000_000 - extraDeductions

-- 税率表一。每档先计入下限处的累计税额，再对超出部分计税，暂不舍入。
def taxHundredths (base : Nat) : Nat :=
  if base ≤ 3_600_000 then base * 3
  else if base ≤ 14_400_000 then 10_800_000 + (base - 3_600_000) * 10
  else if base ≤ 30_000_000 then 118_800_000 + (base - 14_400_000) * 20
  else if base ≤ 42_000_000 then 430_800_000 + (base - 30_000_000) * 25
  else if base ≤ 66_000_000 then 730_800_000 + (base - 42_000_000) * 30
  else if base ≤ 96_000_000 then 1_450_800_000 + (base - 66_000_000) * 35
  else 2_500_800_000 + (base - 96_000_000) * 45

-- 收入额、应纳税所得额、减免前税额。未减预缴，不能直接确定补退税。
def annual (salary labor manuscript license extraDeductions : Nat) :
    Option (Nat × Nat × Nat) := do
  let amount ← incomeAmount salary labor manuscript license
  let base := taxable amount extraDeductions
  let tax ← exactFen (taxHundredths base)
  return (amount, base, tax)

theorem noTaxBelowAllowance (amount extra : Nat) (low : amount ≤ 6_000_000) :
    taxable amount extra = 0 ∧ exactFen (taxHundredths (taxable amount extra)) = some 0 := by
  have h : amount - 6_000_000 = 0 :=
    Nat.le_antisymm (Nat.le_trans (Nat.sub_le_sub_right low 6_000_000)
      (Nat.le_of_eq (Nat.sub_self _))) (Nat.zero_le _)
  unfold taxable
  rw [h, Nat.zero_sub]
  decide

theorem firstBand (base : Nat) (h : base ≤ 3_600_000) :
    taxHundredths base = base * 3 := by
  unfold taxHundredths
  exact ite_eq_left h

-- 从 30 万元整起计算下一笔收入的增量，起点本身仍按第三档计税。
theorem fourthBand (base : Nat) (lo : 30_000_000 ≤ base) (hi : base ≤ 42_000_000) :
    taxHundredths base = 430_800_000 + (base - 30_000_000) * 25 := by
  unfold taxHundredths
  rw [ite_eq_right (Nat.not_le_of_lt (Nat.lt_of_lt_of_le (by decide : 3_600_000 < 30_000_000) lo)),
      ite_eq_right (Nat.not_le_of_lt (Nat.lt_of_lt_of_le (by decide : 14_400_000 < 30_000_000) lo))]
  by_cases h : base ≤ 30_000_000
  · rw [Nat.le_antisymm h lo]
    decide
  · rw [ite_eq_right h, ite_eq_left hi]

-- 以下两条用自然数归纳证明，供边际税额等式使用。
private theorem shiftAbove (x y k : Nat) (lo : k ≤ x) : x + y - k = x - k + y := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    cases x with
    | zero => exact False.elim (Nat.not_succ_le_zero _ lo)
    | succ x =>
      rw [Nat.succ_add, Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]
      exact ih x (Nat.le_of_succ_le_succ lo)

private theorem distribute (x y r : Nat) : (x + y) * r = x * r + y * r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Nat.mul_succ, Nat.mul_succ x, Nat.mul_succ y, ih, ← Nat.add_assoc,
        Nat.add_right_comm (x * r) (y * r) x, Nat.add_assoc]

theorem increaseInFourthBand (base increment : Nat)
    (lo : 30_000_000 ≤ base) (hi : base + increment ≤ 42_000_000) :
    taxHundredths (base + increment) = taxHundredths base + increment * 25 := by
  have le := Nat.le_add_right base increment
  rw [fourthBand _ (Nat.le_trans lo le) hi, fourthBand _ lo (Nat.le_trans le hi),
      shiftAbove base increment _ lo, distribute, Nat.add_assoc]

-- 单次稿酬 2 万元按 20% 预扣。仅当新增税基全在 25% 档，
-- 未舍入的年度税额增量才按此式分解为预扣 2240 元加差额 560 元。
theorem manuscriptRateGap (base : Nat)
    (lo : 30_000_000 ≤ base) (hi : base + 1_120_000 ≤ 42_000_000) :
    incomeAmount 0 0 2_000_000 0 = some 1_120_000 ∧
    exactFen (1_120_000 * 20) = some 224_000 ∧
    taxHundredths (base + 1_120_000) =
      taxHundredths base + (224_000 + 56_000) * 100 := by
  exact ⟨by decide, by decide, increaseInFourthBand base 1_120_000 lo hi⟩

-- 仅有工资 35 万元时，任意非负其他扣除均不能令原税基达到 30 万元。
theorem salaryBelowFourthBand (extra : Nat) : taxable 35_000_000 extra < 30_000_000 :=
  Nat.lt_of_le_of_lt (Nat.sub_le 29_000_000 extra) (by decide)

-- 假设其他扣除为零、工资预缴恰等于工资单算税额、无其他差异。
-- 这一组假设下，年税额比两笔预缴之和多 60 元。
theorem crossingBandExample :
    annual 35_000_000 0 0 0 0 = some (35_000_000, 29_000_000, 4_108_000) ∧
    annual 35_000_000 0 2_000_000 0 0 =
      some (36_120_000, 30_120_000, 4_108_000 + 224_000 + 6_000) := by decide

theorem fourSources :
    grossIncome 14_400_000 2_000_000 500_000 2_000_000 = 18_900_000 ∧
    annual 14_400_000 2_000_000 500_000 2_000_000 6_240_000 =
      some (17_880_000, 5_640_000, 312_000) := by decide

theorem basicAllowance : annual 6_000_000 0 0 0 0 = some (6_000_000, 0, 0) := by decide
theorem excessDeductions : annual 7_000_000 0 0 0 2_000_000 = some (7_000_000, 0, 0) := by decide
theorem smallLabor : annual 6_000_000 100_000 0 0 0 = some (6_080_000, 80_000, 2_400) := by decide
theorem rejectFractionalIncome :
    annual 0 1 0 0 0 = none ∧ annual 0 0 1 0 0 = none ∧ annual 0 0 0 1 0 = none ∧
    annual 0 1 0 4 0 = none := by decide
theorem rejectFractionalTax : annual 6_000_001 0 0 0 0 = none := by decide
theorem topBand : annual 106_000_000 0 0 0 0 = some (106_000_000, 100_000_000, 26_808_000) := by decide

end CN.PIT.Comprehensive
