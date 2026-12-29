-- 中国大陆远洋船员工资减计。资格、天数和归属工资分别由证据核定。
namespace CN.PIT.Seafarer

inductive Registration where
  | international
  | fishing
  | neither
  deriving DecidableEq

def limit (y : Nat) : Nat := if y % 4 = 0 then 366 else 365

-- 年度不在核查范围或天数不可能时暂不作答。反面事实足以单独排除。
def eligible (year : Nat) (reg : Option Registration) (days : Option Nat) : Option Bool :=
  if year < 2019 ∨ 2027 < year ∨ limit year < days.getD 0 then none
  else if reg = some .neither then some false
  else if days.getD 183 < 183 then some false
  else if reg.isSome ∧ days.isSome then some true
  else none

-- 输入已确认属于本政策审查对象的工资，不把其他所得一并折半。
-- 对无优惠的场合只保留本条调整前的工资。单位分，拒绝未处理的尾数。
def included (year : Nat) (reg : Option Registration) (days wage : Option Nat) :
    Option Nat := do
  let ok ← eligible year reg days
  let base ← wage
  if !ok then return base
  else if base % 2 = 0 then return base / 2
  else none

theorem unregistered (y : Nat) (d : Option Nat) (h₁ : 2019 ≤ y) (h₂ : y ≤ 2027)
    (h₃ : d.getD 0 ≤ limit y) : eligible y (some .neither) d = some false := by
  unfold eligible
  rw [ite_eq_right (show ¬ (y < 2019 ∨ 2027 < y ∨ limit y < d.getD 0) from
    fun h => Or.elim h (Nat.not_lt_of_ge h₁) (fun k => Or.elim k
      (Nat.not_lt_of_ge h₂) (Nat.not_lt_of_ge h₃)))]
  rfl

theorem noReliefKeepsPay (y : Nat) (r : Option Registration) (d : Option Nat)
    (w : Nat) (h : eligible y r d = some false) :
    included y r d (some w) = some w := by
  unfold included
  rw [h]
  rfl

theorem oldRule : eligible 2019 (some .international) (some 183) = some true := by decide
theorem shortOfLimit : eligible 2023 (some .international) (some 182) = some false := by decide
theorem atLimit : eligible 2024 (some .fishing) (some 183) = some true := by decide
theorem noStatus : eligible 2025 (some .neither) (some 200) = some false := by decide
theorem missingStatus : eligible 2025 none (some 183) = none := by decide
theorem missingDays : eligible 2026 (some .fishing) none = none := by decide
theorem insufficientDays : eligible 2027 none (some 0) = some false := by decide
theorem invalidDay : eligible 2023 (some .international) (some 366) = none := by decide
theorem leapDay : eligible 2024 (some .international) (some 366) = some true := by decide
theorem afterSunset : eligible 2028 (some .fishing) (some 195) = none := by decide
theorem beforeStart : eligible 2018 (some .international) (some 190) = none := by decide
theorem halfPay : included 2027 (some .fishing) (some 183) (some 3000000) = some 1500000 := by decide
theorem oddFen : included 2026 (some .international) (some 210) (some 101) = none := by decide
theorem unknownPay : included 2024 (some .fishing) (some 210) none = none := by decide

end CN.PIT.Seafarer
