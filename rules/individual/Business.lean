-- 境内自然人经营所得，2023 至 2027 年。金额为人民币分。
namespace CN.Individual.Business

-- individual 限个体工商户。other 限已确定无个体工商户经营所得的经营者。
inductive Kind where
  | individual | other | mixed | unknown

-- 可选辅助计算，仅用于全年、查账且已完成纳税调整的普通情形。
-- 六万元在哪一类所得中申报必须查明。其余准予扣除额须单独去重。
inductive Allowance where
  | business | comprehensive | repeated | unknown

def booksBase (income costsExpensesLosses otherDeductions : Nat)
    (allocation : Allowance) : Option Nat :=
  let net := income - costsExpensesLosses - otherDeductions
  match allocation with
  | .business => some (net - 6_000_000)
  | .comprehensive => some net
  | .repeated | .unknown => none

-- 税率表二。各档下限累计税额加超出部分的税额，内部为百分之一分。
def taxHundredths (base : Nat) : Nat :=
  if base ≤ 3_000_000 then base * 5
  else if base ≤ 9_000_000 then 15_000_000 + (base - 3_000_000) * 10
  else if base ≤ 30_000_000 then 75_000_000 + (base - 9_000_000) * 20
  else if base ≤ 50_000_000 then 495_000_000 + (base - 30_000_000) * 30
  else 1_095_000_000 + (base - 50_000_000) * 35

def exactDivide (n d : Nat) : Option Nat :=
  if 0 < d ∧ n % d = 0 then some (n / d) else none

def eligibleBase (base : Nat) : Nat :=
  if base ≤ 200_000_000 then base else 200_000_000

-- 2023 年国家税务总局公告第 12 号第三条。零税基单独处理，避免除零。
def reduction (kind : Kind) (base other : Nat) : Option Nat :=
  match kind with
  | .other => some 0
  | .mixed | .unknown => none
  | .individual => do
    if base = 0 then
      if other = 0 then some 0 else none
    else
      let part := eligibleBase base
      let partTax ← exactDivide (taxHundredths part) 100
      let allocated ← exactDivide (other * part) base
      if allocated ≤ partTax then exactDivide (partTax - allocated) 2 else none

-- verified 须确认税基已按人汇总、适用政策已核准且无重复扣除。
-- taxable 是经营所得年应纳税所得额，不能填营业额。otherRelief 不含本项减半。
-- 返回减免前税额、个体工商户本项减免额、扣完两项减免的年度税额。
def annual (year : Nat) (kind : Kind) (verified : Option Bool)
    (taxable otherRelief : Option Nat) : Option (Nat × Nat × Nat) := do
  if verified = some true ∧ 2023 ≤ year ∧ year ≤ 2027 then
    let base ← taxable
    let other ← otherRelief
    let tax ← exactDivide (taxHundredths base) 100
    let cut ← reduction kind base other
    if other + cut ≤ tax then some (tax, cut, tax - (other + cut)) else none
  else none

theorem firstBand (base : Nat) (h : base ≤ 3_000_000) :
    taxHundredths base = base * 5 := by
  unfold taxHundredths
  exact ite_eq_left h

theorem aboveCap (base : Nat) (h : 200_000_000 < base) :
    eligibleBase base = 200_000_000 := by
  unfold eligibleBase
  exact ite_eq_right (Nat.not_le_of_lt h)

theorem otherExcluded (base other : Nat) : reduction .other base other = some 0 := by rfl

theorem duplicateRejected (income costs extra : Nat) :
    booksBase income costs extra .repeated = none := by rfl

theorem unverifiedRejected (year : Nat) (kind : Kind) (base other : Option Nat) :
    annual year kind none base other = none := by rfl

theorem booksExample :
    booksBase 25_000_000 10_000_000 1_000_000 .business = some 8_000_000 ∧
    booksBase 25_000_000 10_000_000 1_000_000 .comprehensive = some 14_000_000 ∧
    booksBase 25_000_000 10_000_000 1_000_000 .unknown = none := by decide

-- 国家税务总局三个公开算例，依次检查多户合并、未过限额及超限分摊。
theorem severalBusinesses :
    eligibleBase (80_000_000 + 150_000_000) = 200_000_000 ∧
    annual 2023 .individual (some true) (some (80_000_000 + 150_000_000)) (some 0) =
      some (73_950_000, 31_725_000, 42_225_000) := by decide

theorem lowIncomeExample :
    annual 2023 .individual (some true) (some 8_000_000) (some 200_000) =
      some (650_000, 225_000, 225_000) := by decide

theorem highIncomeExample :
    annual 2027 .individual (some true) (some 240_000_000) (some 600_000) =
      some (77_450_000, 31_475_000, 45_375_000) := by decide

theorem atCap :
    annual 2026 .individual (some true) (some 200_000_000) (some 0) =
      some (63_450_000, 31_725_000, 31_725_000) := by decide

theorem otherBusiness :
    annual 2026 .other (some true) (some 8_000_000) (some 200_000) =
      some (650_000, 0, 450_000) := by decide

theorem uncertainKind :
    annual 2026 .mixed (some true) (some 8_000_000) (some 0) = none ∧
    annual 2026 .unknown (some true) (some 8_000_000) (some 0) = none := by decide

theorem zeroBase :
    annual 2026 .individual (some true) (some 0) (some 0) = some (0, 0, 0) := by decide

theorem inconsistentRelief :
    annual 2026 .other (some true) (some 8_000_000) (some 650_001) = none ∧
    annual 2026 .individual (some true) (some 240_000_000) (some 77_400_000) = none := by decide

theorem fractionalResults :
    annual 2026 .other (some true) (some 1) (some 0) = none ∧
    annual 2026 .individual (some true) (some 20) (some 0) = none ∧
    annual 2026 .individual (some true) (some 240_000_000) (some 1) = none := by decide

theorem outsideYears :
    annual 2022 .individual (some true) (some 8_000_000) (some 0) = none ∧
    annual 2028 .individual (some true) (some 8_000_000) (some 0) = none := by decide

theorem missingInputs :
    annual 2026 .individual (some true) none (some 0) = none ∧
    annual 2026 .individual (some true) (some 8_000_000) none = none ∧
    annual 2026 .individual (some false) (some 8_000_000) (some 0) = none := by decide

end CN.Individual.Business
