namespace CN.Individual.Performance

-- The service and attribution are factual inputs. Payment location is immaterial.
def domestic (year : Nat) (personalService performedInCN specialRule _paidOffshore : Option Bool) : Option Bool :=
  if year < 2019 then none
  else if personalService = some true ∧ performedInCN = some true ∧ specialRule = some false
       then some true else none

-- Tests only the domestic-source exclusion from regulation 4.
def failsForeignSource (sourceCN : Option Bool) : Option Bool :=
  if sourceCN = some true then some true else none

-- Only Article 17 of the Canada agreement, for a covered performer active in China.
-- true = China may tax, false = exempt under official exchange.
def mayTax (year : Nat) (canadianTreatyResident coveredInCN officialExchange : Option Bool) : Option Bool :=
  if year < 2019 ∨ 2020 < year then none
  else if canadianTreatyResident = some true ∧ coveredInCN = some true then
    match officialExchange with
    | none => none
    | some e => some (!e)
  else none

theorem firstYear : domestic 2019 (some true) (some true) (some false) (some true) = some true := by decide
theorem special : domestic 2019 (some true) (some true) (some true) none = none := by decide
theorem missing : domestic 2020 none (some true) (some false) none = none := by decide
theorem earlier : domestic 2018 (some true) (some true) (some false) none = none := by decide
theorem noForeign : failsForeignSource (some true) = some true := by decide
theorem commercial : mayTax 2019 (some true) (some true) (some false) = some true := by decide
theorem exchange : mayTax 2020 (some true) (some true) (some true) = some false := by decide
theorem treatyUnknown : mayTax 2020 none (some true) (some false) = none := by decide
theorem outside : mayTax 2021 (some true) (some true) (some false) = none := by decide

end CN.Individual.Performance
