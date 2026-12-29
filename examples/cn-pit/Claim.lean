open CN.PIT
def familyClaim := Family.annual 2025
    (some [⟨2018, 5, 12, .skip, .full⟩, ⟨2025, 7, 0, .half, .skip⟩])
    (some (.shared 1960 3 150000 [150000]))
    (some (.claim (some ⟨12, .major⟩) none .skip))
def yearly := familyClaim.bind fun family =>
    Comprehensive.annual 20000000 2000000 500000 2000000 (2400000 + family)
theorem caseDeductions : familyClaim = some 6600000 := by decide
theorem caseAnnual : yearly = some (23480000, 8480000, 596000) := by decide
theorem caseFiling :
    settlement 2025 (some true) (yearly.map (fun x => x.2.2)) (some 0) (some 630000)
      none (some true) (some true) (some false) (some true)
    = some (-34000, .mustFile) := by decide

def amountAnnual : Option Nat := yearly.map fun x => x.2.2
def amountRefund : Option Nat := do
  let (n, _) ← settlement 2025 (some true) amountAnnual (some 0) (some 630000) none
    (some true) (some true) (some false) (some true)
  if n < 0 then some n.natAbs else none
