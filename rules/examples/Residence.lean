-- 国内法下居民个人身份。税收住所与合规天数由外部事实核定。
-- 数据缺失或无法确定全年结果时返回 none。这里只建模居民身份。
namespace CN.PIT

def calendarLimit (year : Nat) : Nat :=
  if year % 400 = 0 ∨ (year % 4 = 0 ∧ year % 100 ≠ 0) then 366 else 365

def residentStatus (year : Nat) (domicile : Option Bool)
    (days : Option Nat) (yearClosed : Bool) : Option Bool :=
  if year < 2019 then none
  else if days.getD 0 > calendarLimit year then none
  else if domicile = some true then some true
  else if days.getD 0 ≥ 183 then some true
  else if domicile = some false ∧ days.isSome ∧ yearClosed then some false
  else none

theorem atThreshold : residentStatus 2025 (some false) (some 183) true = some true := by decide
theorem belowThreshold : residentStatus 2025 (some false) (some 182) true = some false := by decide
theorem zeroDays : residentStatus 2025 (some false) (some 0) true = some false := by decide
theorem domesticDomicile : residentStatus 2025 (some true) none true = some true := by decide
theorem yearInProgress : residentStatus 2026 (some false) (some 182) false = none := by decide
theorem alreadyEnough : residentStatus 2026 (some false) (some 183) false = some true := by decide
theorem missingDomicile : residentStatus 2025 none (some 182) true = none := by decide
theorem missingDays : residentStatus 2025 (some false) none true = none := by decide
theorem invalidDays : residentStatus 2025 (some false) (some 366) true = none := by decide
theorem leapYear : residentStatus 2024 (some false) (some 366) true = some true := by decide
theorem wrongPeriod : residentStatus 2018 (some false) (some 200) true = none := by decide

end CN.PIT
