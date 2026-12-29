-- 中国大陆国内个税法，金额均为人民币分。见 CrossBorder.json 的证据前提。
-- 所有年度天数按完整公历年度输入。协定另核，国籍不代替税收住所。
namespace CN.Individual.CrossBorder

def calendar (year : Nat) : Nat :=
  if year % 400 = 0 ∨ (year % 4 = 0 ∧ year % 100 ≠ 0) then 366 else 365

def resident (year : Nat) (domicile : Option Bool) (days : Option Nat) : Option Bool :=
  if year < 2019 ∨ 2027 < year ∨ calendar year < days.getD 0 then none
  else if domicile = some true then some true
  else if 183 ≤ days.getD 0 then some true
  else if domicile = some false ∧ days.isSome then some false
  else none

structure Prior where
  year : Nat
  days : Nat
  longestExit : Nat

-- 按前一年到前六年倒序。跨年离境等须先确定每一年的法定归属。
def consecutive (expected : Nat) : List Prior → Option Bool
  | [] => some true
  | p :: rest => do
    if p.year ≠ expected ∨ calendar p.year < p.days + p.longestExit then none
    else
      let ok ← consecutive (expected - 1) rest
      return ok && decide (183 ≤ p.days) && decide (p.longestExit ≤ 30)

def priorSix (year : Nat) (history : Option (List Prior)) : Option Bool := do
  if year < 2019 ∨ 2027 < year then none
  else if year < 2025 then some false
  else
    let rows ← history
    if rows.length = 6 then consecutive (year - 1) rows else none

inductive Band where
  | shortStay
  | nonresident
  | residentRelief
  | worldwide
  deriving DecidableEq

def nonresidentBand (days : Nat) : Band :=
  if days ≤ 90 then .shortStay else .nonresident

-- 有住所或此前六年连续达标，按居民全球口径。缺少备案核实不能直接给出优惠。
def scope (year : Nat) (domicile : Option Bool) (days : Option Nat)
    (history : Option (List Prior)) (filed : Option Bool) : Option Band := do
  let isResident ← resident year domicile days
  let hasHome ← domicile
  if hasHome then return .worldwide
  else if isResident then
    let six ← priorSix year history
    if six then return .worldwide
    else if filed = some true then return .residentRelief
    else none
  else return nonresidentBand (← days)

-- 同一支付月，按工资所属期间分别列示。境内支付或负担包含视同负担。
-- 境内工作半日数按公告核实，不能用居住日数乘二替代。
structure Wage where
  grossFen : Nat
  domesticFen : Nat
  periodDays : Nat
  cnHalfDays : Nat

def exact (numerator denominator : Nat) : Option Nat :=
  if denominator = 0 ∨ numerator % denominator ≠ 0 then none
  else some (numerator / denominator)

def valid (w : Wage) : Bool :=
  decide (0 < w.periodDays ∧ w.periodDays ≤ 366 ∧ w.cnHalfDays ≤ 2 * w.periodDays ∧
    w.domesticFen ≤ w.grossFen)

-- 普通雇员境内来源额，与其中实际纳入计税的金额分开。
def domesticSource (w : Wage) : Option Nat :=
  if valid w then exact (w.grossFen * w.cnHalfDays) (2 * w.periodDays) else none

def allocated (band : Band) (w : Wage) : Option Nat :=
  if valid w then
    let total := 2 * w.periodDays
    match band with
    | .shortStay => exact (w.domesticFen * w.cnHalfDays) total
    | .nonresident => domesticSource w
    | .residentRelief => do
      let exempt ← exact ((w.grossFen - w.domesticFen) * (total - w.cnHalfDays)) total
      return w.grossFen - exempt
    | .worldwide => some w.grossFen
  else none

def income (band : Band) : List Wage → Option Nat
  | [] => some 0
  | w :: ws => do
    let current ← allocated band w
    let rest ← income band ws
    return current + rest

-- 表三。输入为减除费用后的月应纳税所得额（分），内部税额单位为百分之一分。
def tax100 (base : Nat) : Nat :=
  if base ≤ 300000 then base * 3
  else if base ≤ 1200000 then base * 10 - 2100000
  else if base ≤ 2500000 then base * 20 - 14100000
  else if base ≤ 3500000 then base * 25 - 26600000
  else if base ≤ 5500000 then base * 30 - 44100000
  else if base ≤ 8000000 then base * 35 - 71600000
  else base * 45 - 151600000

def nonresidentTax (monthlyFen : Nat) : Option Nat :=
  exact (tax100 (monthlyFen - 500000)) 100

-- 仅非居民按月算税。居民返回该月纳入年度的收入额，税额槽为空。
def result (band : Band) (amount : Nat) : Option (Band × Nat × Option Nat) :=
  match band with
  | .shortStay | .nonresident => do
    let tax ← nonresidentTax amount
    return (band, amount, some tax)
  | .residentRelief | .worldwide => some (band, amount, none)

def assess (year : Nat) (domicile : Option Bool) (days : Option Nat)
    (history : Option (List Prior)) (filed domesticOnly : Option Bool)
    (wages : Option (List Wage)) : Option (Band × Nat × Option Nat) := do
  if domesticOnly = some true then
    let band ← scope year domicile days history filed
    let amount ← income band (← wages)
    result band amount
  else none

-- 仅检验外籍居民选择的互斥与年内固定性，不判定单项津补贴是否符合免税条件。
def allowanceCompatible (year : Nat) (foreignNational domicile : Option Bool)
    (days : Option Nat) (additional exempt switched : Option Bool) : Option Bool := do
  if year < 2024 ∨ 2027 < year ∨ foreignNational ≠ some true ∨
      resident year domicile days ≠ some true then none
  else
    let a ← additional
    let e ← exempt
    let s ← switched
    return !(a && e) && !s

-- 全称边界与组合命题。
theorem atMostNinety (d : Nat) (h : d ≤ 90) : nonresidentBand d = .shortStay :=
  ite_eq_left h

theorem aboveNinety (d : Nat) (h : 90 < d) (_nonresident : d < 183) :
    nonresidentBand d = .nonresident := ite_eq_right (Nat.not_le_of_lt h)

theorem noTreatyDefault (y : Nat) (home : Option Bool) (d : Option Nat)
    (ps : Option (List Prior)) (filed : Option Bool) (ws : Option (List Wage)) :
    assess y home d ps filed none ws = none := by rfl

theorem monthlyThreshold (amount : Nat) (h : amount ≤ 500000) :
    nonresidentTax amount = some 0 := by
  have hz : amount - 500000 = 0 := Nat.le_antisymm
    (Nat.le_trans (Nat.sub_le_sub_right h 500000) (Nat.le_of_eq (Nat.sub_self _))) (Nat.zero_le _)
  unfold nonresidentTax
  rw [hz]
  decide

theorem monthFirstBand (base : Nat) (h : base ≤ 300000) : tax100 base = base * 3 :=
  ite_eq_left h

theorem noResidentMonthlyTax (amount : Nat) :
    result .worldwide amount = some (.worldwide, amount, none) ∧
    result .residentRelief amount = some (.residentRelief, amount, none) := by
  exact ⟨rfl, rfl⟩

theorem beforeSixYears (history : Option (List Prior)) : priorSix 2024 history = some false := by rfl

-- 纯合成的六年边界，倒序从2024到2019。
def sampleHistory (days exitDays : Nat) : List Prior :=
  [⟨2024, 183, 30⟩, ⟨2023, 183, 30⟩, ⟨2022, 183, 30⟩, ⟨2021, 183, 30⟩,
   ⟨2020, 183, 30⟩, ⟨2019, days, exitDays⟩]

theorem sixYears : priorSix 2025 (some (sampleHistory 183 30)) = some true := by decide
theorem longExit : priorSix 2025 (some (sampleHistory 183 31)) = some false := by decide
theorem shortYear : priorSix 2025 (some (sampleHistory 182 30)) = some false := by decide
theorem wrongYears : priorSix 2026 (some (sampleHistory 183 30)) = none := by decide
theorem missingYear : priorSix 2025 (some [⟨2024, 183, 30⟩]) = none := by decide
theorem unknownHistory : scope 2025 (some false) (some 183) none (some true) = none := by decide
theorem missingFiling : scope 2024 (some false) (some 183) none none = none := by decide
theorem yesHome : resident 2025 (some true) (some 0) = some true := by decide
theorem unknownHome : resident 2025 none (some 182) = none := by decide
theorem day182 : resident 2025 (some false) (some 182) = some false := by decide
theorem day183 : resident 2025 (some false) (some 183) = some true := by decide
theorem outOfRange : resident 2025 (some false) (some 366) = none := by decide
theorem leapYear : resident 2024 (some false) (some 366) = some true := by decide
theorem halfDay : domesticSource ⟨3000000, 0, 30, 1⟩ = some 50000 := by decide
theorem invalidPay : allocated .shortStay ⟨1200000, 1200001, 30, 60⟩ = none := by decide
theorem missingDays : resident 2025 (some false) none = none := by decide
theorem taxAtFiveThousand : nonresidentTax 500000 = some 0 := by decide
theorem taxAtEightThousand : nonresidentTax 800000 = some 9000 := by decide
theorem fractionalTax : nonresidentTax 500001 = none := by decide
theorem fractionalSource : domesticSource ⟨1, 0, 30, 1⟩ = none := by decide

-- 同笔3万元，境内支付或负担1.2万元，境内工作15天，共30天。
theorem day90 :
    assess 2025 (some false) (some 90) none none (some true)
      (some [⟨3000000, 1200000, 30, 30⟩]) = some (.shortStay, 600000, some 3000) := by decide
theorem day91 :
    assess 2025 (some false) (some 91) none none (some true)
      (some [⟨3000000, 1200000, 30, 30⟩]) = some (.nonresident, 1500000, some 79000) := by decide
theorem withRelief :
    assess 2025 (some false) (some 183) (some (sampleHistory 183 31)) (some true) (some true)
      (some [⟨3000000, 1200000, 30, 30⟩]) = some (.residentRelief, 2100000, none) := by decide
theorem worldwideAfterSix :
    assess 2025 (some false) (some 183) (some (sampleHistory 183 30)) none (some true)
      (some [⟨3000000, 1200000, 30, 30⟩]) = some (.worldwide, 3000000, none) := by decide
theorem oncePerMonth :
    assess 2025 (some false) (some 125) none none (some true)
      (some [⟨400000, 400000, 15, 30⟩, ⟨400000, 400000, 15, 30⟩]) =
      some (.nonresident, 800000, some 9000) := by decide
theorem treatyOutside :
    assess 2025 (some false) (some 90) none none (some false)
      (some [⟨3000000, 1200000, 30, 30⟩]) = none := by decide
theorem foreignChoice :
    allowanceCompatible 2027 (some true) (some false) (some 183)
      (some false) (some true) (some false) = some true := by decide
theorem cannotCombine :
    allowanceCompatible 2025 (some true) (some true) none
      (some true) (some true) (some false) = some false := by decide
theorem cannotSwitch :
    allowanceCompatible 2025 (some true) (some true) none
      (some true) (some false) (some true) = some false := by decide
theorem expiredChoice :
    allowanceCompatible 2028 (some true) (some true) none
      (some true) (some false) (some false) = none := by decide
theorem nonresidentNotCovered :
    allowanceCompatible 2025 (some true) (some false) (some 182)
      (some true) (some false) (some false) = none := by decide

end CN.Individual.CrossBorder
