-- 普通累计预扣口径。各任职单位分别计算，年终按同一居民个人汇总。
namespace CN.PIT.Employers

def employerAllowance (months : List Nat) : Option Nat :=
  if months.isEmpty || !(months.all (fun n => 1 ≤ n && n ≤ 12)) then none
  else some (months.sum * 500000)

def annualBase (salaryByEmployer : List Nat) (otherIncomeAmount deductions : Nat) : Nat :=
  salaryByEmployer.sum + otherIncomeAmount - 6000000 - deductions

def gap (months : Option (List Nat)) : Option Int := do
  let entries ← months
  let sum ← employerAllowance entries
  return Int.ofNat sum - 6000000

-- 无论有多少单位、工资如何拆分，只要总数相同，年度税基不变。
theorem sameAnnualBase (xs ys : List Nat) (other deductions : Nat) (eq : xs.sum = ys.sum) :
    annualBase xs other deductions = annualBase ys other deductions := by
  unfold annualBase
  rw [eq]

theorem mergeTwo (a b other deductions : Nat) :
    annualBase [a,b] other deductions = annualBase [a+b] other deductions := by
  apply sameAnnualBase
  change a + (b + 0) = a + b + 0
  rfl

theorem fullOverlap : gap (some [12,12]) = some 6000000 := by decide
theorem jobChange : gap (some [5,7]) = some 0 := by decide
theorem partOverlap : gap (some [8,6]) = some 1000000 := by decide
theorem impossibleMonth : gap (some [13]) = none := by decide
theorem emptyMonths : gap (some []) = none := by decide
theorem missingMonths : gap none = none := by decide
theorem belowAllowance : annualBase [2400000,3200000] 0 0 = 0 := by decide

end CN.PIT.Employers
