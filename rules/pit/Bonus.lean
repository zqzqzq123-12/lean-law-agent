-- 居民个人一笔已核准可单独计税的全年一次性奖金。法源、单位及限制见 Bonus.json。
namespace CN.PIT.Bonus

-- 各档为税率百分数与月速算扣除数（元）。比较 12 倍月上限，避免先除 12 丢精度。
def bracket (amountFen : Nat) : Nat × Nat :=
  if amountFen ≤ 3000 * 12 * 100 then (3, 0)
  else if amountFen ≤ 12000 * 12 * 100 then (10, 210)
  else if amountFen ≤ 25000 * 12 * 100 then (20, 1410)
  else if amountFen ≤ 35000 * 12 * 100 then (25, 2660)
  else if amountFen ≤ 55000 * 12 * 100 then (30, 4410)
  else if amountFen ≤ 80000 * 12 * 100 then (35, 7160)
  else (45, 15160)

-- 输入为分。两式暂以 1/100 分计算，1 元 = 10000 个该单位。
-- 年表各档上限和速算扣除数均为月表对应值的 12 倍。
def annualTax100 (taxableFen : Nat) : Nat :=
  let (rate, monthlyOffset) := bracket taxableFen
  rate * taxableFen - monthlyOffset * 12 * 10000

def bonusTax100 (bonusFen : Nat) : Nat :=
  let (rate, monthlyOffset) := bracket bonusFen
  rate * bonusFen - monthlyOffset * 10000

-- 两方案各自从全年收入额减费用。Nat 减法使负余额归零。
-- 减免、抵免、预缴前总税额，顺序固定为 (单独, 并入)，单位分。
def compareTax (year : Nat) (resident eligible : Option Bool)
    (otherIncomeFen extraDeductionsFen bonusFen : Option Nat) : Option (Nat × Nat) :=
  if resident = some true ∧ eligible = some true then do
    let income ← otherIncomeFen
    let extra ← extraDeductionsFen
    let b ← bonusFen
    if 2024 ≤ year ∧ year ≤ 2027 ∧ 0 < b then
      let deduction := 6000000 + extra
      let regular := annualTax100 (income - deduction)
      let special := bonusTax100 b
      let combined := annualTax100 (income + b - deduction)
      if regular % 100 = 0 ∧ special % 100 = 0 ∧ combined % 100 = 0 then
        some (regular / 100 + special / 100, combined / 100)
      else none
    else none
  else none

-- 扣除已用足，且并入后的税基仍在第一档时，两种方案精确税额相同。
theorem firstBracketTie (base b : Nat) (h : base + b ≤ 3600000) :
    annualTax100 base + bonusTax100 b = annualTax100 (base + b) := by
  have hx := Nat.le_trans (Nat.le_add_right base b) h
  have hb := Nat.le_trans (Nat.le_add_left b base) h
  unfold annualTax100 bonusTax100 bracket
  rw [ite_eq_left hx, ite_eq_left hb, ite_eq_left h]
  exact (Nat.mul_add 3 base b).symm

private theorem exhausted {n d : Nat} (h : n ≤ d) : n - d = 0 := by
  induction h with
  | refl => exact Nat.sub_self n
  | step _ ih => rw [Nat.sub_succ, ih]; rfl

-- 即使计入奖金也未超过扣除总额时，并入税额为零。单独方案仍计整笔奖金税。
theorem coveredByDeductions (year income extra b : Nat)
    (hy : 2024 ≤ year ∧ year ≤ 2027) (hb : 0 < b)
    (hc : income + b ≤ 6000000 + extra) (whole : bonusTax100 b % 100 = 0) :
    compareTax year (some true) (some true) (some income) (some extra) (some b) =
      some (bonusTax100 b / 100, 0) := by
  have hi := Nat.le_trans (Nat.le_add_right income b) hc
  dsimp only [compareTax, Bind.bind, Option.bind, ite_true]
  rw [ite_eq_left (And.intro hy.left (And.intro hy.right hb))]
  rw [exhausted hi, exhausted hc]
  have zero : annualTax100 0 % 100 = 0 := by decide
  rw [ite_eq_left (And.intro zero (And.intro whole zero))]
  exact congrArg (fun n => some (n, 0)) (Nat.zero_add _)

-- 人工构造的边界例。18,000 元的奖金在三种收入下分别并入更低、相等、单独更低。
theorem unusedAllowance :
    compareTax 2024 (some true) (some true) (some 5000000) (some 0) (some 1800000) =
      some (54000, 24000) := by decide
theorem deductionTie :
    compareTax 2025 (some true) (some true) (some 7000000) (some 1000000) (some 1800000) =
      some (54000, 54000) := by decide
theorem separateLower :
    compareTax 2027 (some true) (some true) (some 12000000) (some 0) (some 1800000) =
      some (402000, 528000) := by decide

-- 同为 8 万元其他收入，奖金从 36,000 元增至 36,001 元，较低税额的方案反转。
theorem atThreshold :
    compareTax 2026 (some true) (some true) (some 8000000) (some 0) (some 3600000) =
      some (168000, 308000) := by decide
theorem overThreshold :
    compareTax 2026 (some true) (some true) (some 8000000) (some 0) (some 3600100) =
      some (399010, 308010) := by decide
theorem oneFenOver : bonusTax100 3600001 = 33900010 := by decide
theorem fractionalTax :
    compareTax 2026 (some true) (some true) (some 8000000) (some 0) (some 3600001) =
      none := by decide
theorem missingDeduction :
    compareTax 2025 (some true) (some true) (some 5000000) none (some 1800000) =
      none := by decide
theorem ineligible :
    compareTax 2025 (some true) (some false) (some 5000000) (some 0) (some 1800000) =
      none := by decide
theorem nonresident :
    compareTax 2025 (some false) (some true) (some 5000000) (some 0) (some 1800000) =
      none := by decide
theorem expired :
    compareTax 2028 (some true) (some true) (some 5000000) (some 0) (some 1800000) =
      none := by decide
end CN.PIT.Bonus
