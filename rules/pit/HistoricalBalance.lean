namespace CN.PIT.HistoricalBalance

-- 居民普通境内综合所得。最终应纳税额已扣除依法核定的减免税额。
def balance (year : Nat) (resident : Option Bool) (finalTax prepaid : Option Nat) : Option Int :=
  if (year = 2022 ∨ year = 2023) ∧ resident = some true then do
    let t ← finalTax
    let p ← prepaid
    return Int.ofNat t - Int.ofNat p
  else none

theorem positive : balance 2022 (some true) (some 80000) (some 30000) = some 50000 := by decide
theorem negative : balance 2023 (some true) (some 30000) (some 80000) = some (-50000) := by decide
theorem equal : balance 2023 (some true) (some 10) (some 10) = some 0 := by decide
theorem earlier : balance 2021 (some true) (some 10) (some 10) = none := by decide
theorem later : balance 2024 (some true) (some 10) (some 10) = none := by decide
theorem noTaxData : balance 2022 (some true) none (some 10) = none := by decide
theorem noPrepaid : balance 2023 (some true) (some 10) none = none := by decide
theorem nonresident : balance 2022 (some false) (some 10) (some 10) = none := by decide
theorem missingStatus : balance 2023 none (some 10) (some 10) = none := by decide

end CN.PIT.HistoricalBalance
