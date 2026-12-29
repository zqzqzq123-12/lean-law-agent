-- 六税两费减半。调用前必须核实主体资格和每个项目已经享受其他减免后的剩余应纳额。
namespace CN.Individual.Relief
inductive Levy where
  | resource | water | urban | building | land | stamp | securities | farmland
  | education | localEducation | other
  deriving DecidableEq
def covered : Levy → Bool
  | .resource | .urban | .building | .land | .stamp | .farmland
  | .education | .localEducation => true
  | .water | .securities | .other => false
def payable (year : Nat) (levy : Levy) (eligible : Option Bool)
    (remainingFen : Option Nat) : Option Nat := do
  let amount ← remainingFen
  if year < 2023 ∨ 2027 < year then none
  else if covered levy = false then some amount
  else do
    let ok ← eligible
    if !ok then some amount
    else if amount % 2 = 0 then some (amount / 2) else none

theorem waterOutside (y x : Nat) (h : ¬ (y < 2023 ∨ 2027 < y)) (b : Option Bool) :
    payable y .water b (some x) = some x := by
  change (if y < 2023 ∨ 2027 < y then none else _) = _
  rw [ite_eq_right h]
  rfl
theorem unknownAmount (y : Nat) (k : Levy) (ok : Option Bool) :
    payable y k ok none = none := rfl
theorem urbanTax : payable 2026 .urban (some true) (some 7000) = some 3500 := by decide
theorem securitiesExcluded : payable 2026 .securities (some true) (some 7000) = some 7000 := by decide
theorem missedYear : payable 2028 .building (some true) (some 7000) = none := by decide
theorem endYear : payable 2027 .education (some true) (some 3000) = some 1500 := by decide
theorem oddFen : payable 2025 .stamp (some true) (some 101) = none := by decide
theorem eligibilityMissing : payable 2025 .building none (some 5000) = none := by decide
end CN.Individual.Relief
