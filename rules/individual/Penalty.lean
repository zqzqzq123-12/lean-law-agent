namespace CN.Individual.Penalty

-- Only for confirmed taxpayer evasion under art.63(1). Rate in percent.
def rateOK (year : Nat) (established : Option Bool) (pct : Option Nat) : Option Bool := do
  if year < 2016 ∨ established ≠ some true then none
  else
    let r ← pct
    return decide (50 ≤ r ∧ r ≤ 500)

-- Exact inverse only for face-value reconciliation. Not an assessment.
def implied (year : Nat) (established : Option Bool) (pct amount : Option Nat) : Option Nat := do
  if rateOK year established pct ≠ some true then none
  else
    let r ← pct
    let a ← amount
    if a = 0 ∨ (100 * a) % r ≠ 0 then none else some (100 * a / r)

def add (a b : Option Nat) : Option Nat := do
  let x ← a
  let y ← b
  return x + y

def residual (total part : Option Nat) : Option Nat := do
  let t ← total
  let p ← part
  if p ≤ t then some (t - p) else none

theorem lower : implied 2016 (some true) (some 50) (some 500) = some 1000 := by decide
theorem upper : implied 2020 (some true) (some 500) (some 5000) = some 1000 := by decide
theorem below : rateOK 2020 (some true) (some 49) = some false := by decide
theorem above : rateOK 2020 (some true) (some 501) = some false := by decide
theorem unknown : implied 2020 none (some 50) (some 500) = none := by decide
theorem missing : implied 2020 (some true) (some 50) none = none := by decide
theorem fractional : implied 2020 (some true) (some 300) (some 1) = none := by decide
theorem period : rateOK 2015 (some true) (some 100) = none := by decide
theorem sumMissing : add none (some 1) = none := by decide
theorem negative : residual (some 1) (some 2) = none := by decide
theorem zeroGap : residual (some 7) (some 7) = some 0 := by decide

end CN.Individual.Penalty
