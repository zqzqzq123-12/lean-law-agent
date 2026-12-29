-- 2023 至 2026 年中国居民个人的五项专项附加扣除。金额为人民币分。
-- 在 Family.json 列明的事实已核定时调用 annual。未知时整组传 none。
namespace CN.PIT.Family

inductive Share where
  | skip
  | half
  | full

def Share.monthly : Share → Nat
  | .skip => 0
  | .half => 100000
  | .full => 200000

-- 起算月计入当年。外层先检查月份范围。
def monthsFrom (year startYear startMonth : Nat) : Nat :=
  if startYear < year then 12 else if startYear = year then 13 - startMonth else 0

structure Child where
  birthYear : Nat
  birthMonth : Nat
  educationMonths : Nat
  care : Share
  education : Share

-- 照护按出生至满三岁前连续符合条件的通常情形计算。
-- 教育月数由学前或全日制学历教育资料核定，在此检查与三岁起点相容。
def childFen (year : Nat) (c : Child) : Option Nat :=
  let born := monthsFrom year c.birthYear c.birthMonth
  let afterThree := monthsFrom year (c.birthYear + 3) c.birthMonth
  if c.birthYear = 0 ∨ year < c.birthYear ∨ c.birthMonth = 0 ∨ 12 < c.birthMonth
      ∨ afterThree < c.educationMonths then none
  else some ((born - afterThree) * c.care.monthly + c.educationMonths * c.education.monthly)

def childrenFen (year : Nat) : List Child → Option Nat
  | [] => some 0
  | c :: cs => do
    let amount ← childFen year c
    let rest ← childrenFen year cs
    return amount + rest

-- 取本年赡养范围内最早满六十周岁的适格老人的出生年月，不能按人数重复扣。
inductive Elder where
  | skip
  | only (birthYear birthMonth : Nat)
  | shared (birthYear birthMonth myFen : Nat) (othersFen : List Nat)

def elderMonths (year birthYear birthMonth : Nat) : Option Nat :=
  if birthYear = 0 ∨ birthMonth = 0 ∨ 12 < birthMonth ∨ year < birthYear + 60 then none
  else some (monthsFrom year (birthYear + 60) birthMonth)

-- v1 仅支持分摊表齐全且恰好分配全部额度的方案。其他方案交由外部核实。
def sharedMonthly (myFen : Nat) (othersFen : List Nat) : Option Nat :=
  if 150000 < myFen then none
  else if othersFen.all (fun x => x ≤ 150000) ∧ myFen + othersFen.sum = 300000
    then some myFen else none

def elderFen (year : Nat) : Elder → Option Nat
  | .skip => some 0
  | .only y m => do
    let months ← elderMonths year y m
    return months * 300000
  | .shared y m mine others => do
    let rate ← sharedMonthly mine others
    let months ← elderMonths year y m
    return months * rate

inductive City where
  | major
  | other (districtRegisteredPopulation : Nat)

def City.monthly : City → Nat
  | .major => 150000
  | .other n => if 1000000 < n then 110000 else 80000

structure Rent where
  months : Nat
  city : City

structure Loan where
  months : Nat
  priorMonths : Nat
  bothPremarital : Bool

inductive Spouse where
  | skip
  | rentSameCity
  | rentOtherCity
  | loanFull
  | loanHalf

-- .skip 表示本人本年度明确不申报住房两项。未知用 annual 的 none。
-- .claim 的两个 Option 表示本人是否申报该项，末项为配偶全年申报情况。
inductive Housing where
  | skip
  | claim (rent : Option Rent) (loan : Option Loan) (spouse : Spouse)

def rentFen (r : Rent) : Option Nat :=
  if r.months = 0 ∨ 12 < r.months then none else some (r.months * r.city.monthly)

def loanFen (l : Loan) (half : Bool) : Option Nat :=
  if 240 < l.priorMonths + l.months then none
  else if l.months = 0 ∨ 12 < l.months ∨ (half = true ∧ l.bothPremarital = false) then none
  else some (l.months * (if half then 50000 else 100000))

def housingFen : Housing → Option Nat
  | .skip => some 0
  | .claim rent loan spouse =>
    match rent, loan with
    | some _, some _ => none
    | none, none => none
    | some r, none =>
      match spouse with
      | .skip | .rentOtherCity => rentFen r
      | .rentSameCity | .loanFull | .loanHalf => none
    | none, some l =>
      match spouse with
      | .skip => loanFen l false
      | .loanHalf => loanFen l true
      | .rentSameCity | .rentOtherCity | .loanFull => none

def annual (year : Nat) (children : Option (List Child)) (elder : Option Elder)
    (housing : Option Housing) : Option Nat := do
  if year < 2023 ∨ 2026 < year then none
  else
    let h ← housingFen (← housing)
    let e ← elderFen year (← elder)
    let c ← childrenFen year (← children)
    return c + e + h

-- 全称命题。任一方的租金与另一方的贷款利息冲突，不要求月份重叠。
theorem ownConflict (r : Rent) (l : Loan) (s : Spouse) :
    housingFen (.claim (some r) (some l) s) = none := by rfl

theorem spouseLoanConflict (r : Rent) :
    housingFen (.claim (some r) none .loanFull) = none := by rfl

theorem spouseRentConflict (l : Loan) :
    housingFen (.claim none (some l) .rentOtherCity) = none := by rfl

theorem annualConflict (y : Nat) (cs : Option (List Child)) (e : Option Elder)
    (r : Rent) (l : Loan) (s : Spouse) :
    annual y cs e (some (.claim (some r) (some l) s)) = none := by
  unfold annual
  split <;> rfl

theorem educationOverWindow (y : Nat) (c : Child)
    (h : monthsFrom y (c.birthYear + 3) c.birthMonth < c.educationMonths) :
    childFen y c = none := by
  unfold childFen
  exact ite_eq_left (.inr (.inr (.inr (.inr h))))

theorem sharedOverCap (mine : Nat) (others : List Nat) (h : 150000 < mine) :
    sharedMonthly mine others = none := by
  unfold sharedMonthly
  exact ite_eq_left h

theorem loanOverLimit (l : Loan) (half : Bool) (h : 240 < l.priorMonths + l.months) :
    loanFen l half = none := by
  unfold loanFen
  exact ite_eq_left h

theorem noPartialTotal (y : Nat) (cs : Option (List Child)) (e : Option Elder) :
    annual y cs e none = none := by
  unfold annual
  split <;> rfl

-- 新生儿、三岁衔接及同年多名子女。
theorem decemberBirth : childFen 2023 ⟨2023, 12, 0, .full, .skip⟩ = some 200000 := by decide
theorem thirdBirthday : childFen 2025 ⟨2022, 7, 6, .half, .full⟩ = some 1800000 := by decide
theorem noOverlap : childFen 2025 ⟨2022, 7, 7, .full, .full⟩ = none := by decide
theorem wrongMonth : childFen 2025 ⟨2022, 0, 0, .full, .skip⟩ = none := by decide
theorem decemberSixty : elderFen 2025 (.only 1965 12) = some 300000 := by decide
theorem tooYoung : elderFen 2025 (.only 1966 1) = none := by decide
theorem elderCap : elderFen 2025 (.shared 1960 1 150000 [150000]) = some 1800000 := by decide
theorem oneFenOver : elderFen 2025 (.shared 1960 1 150001 [149999]) = none := by decide
theorem siblingOver : elderFen 2025 (.shared 1960 1 149999 [150001]) = none := by decide
theorem poolOver : elderFen 2025 (.shared 1960 1 150000 [150000, 1]) = none := by decide
theorem cityThreshold : rentFen ⟨12, .other 1000000⟩ = some 960000 := by decide
theorem aboveThreshold : rentFen ⟨12, .other 1000001⟩ = some 1320000 := by decide
theorem sameCityRent : housingFen (.claim (some ⟨6, .major⟩) none .rentSameCity) = none := by decide
theorem differentCities :
    housingFen (.claim (some ⟨6, .major⟩) none .rentOtherCity) = some 900000 := by decide
theorem lastLoanMonth :
    housingFen (.claim none (some ⟨1, 239, false⟩) .skip) = some 100000 := by decide
theorem pastLastLoanMonth :
    housingFen (.claim none (some ⟨1, 240, false⟩) .skip) = none := by decide
theorem premaritalHalf :
    housingFen (.claim none (some ⟨12, 0, true⟩) .loanHalf) = some 600000 := by decide
theorem invalidHalf :
    housingFen (.claim none (some ⟨12, 0, false⟩) .loanHalf) = none := by decide
theorem sameYearConflict :
    annual 2025 (some []) (some .skip)
      (some (.claim (some ⟨6, .major⟩) (some ⟨6, 0, false⟩) .skip)) = none := by decide
theorem mixedFamily :
    annual 2025 (some [⟨2018, 5, 12, .skip, .full⟩, ⟨2025, 7, 0, .half, .skip⟩])
      (some (.shared 1960 3 150000 [150000]))
      (some (.claim (some ⟨12, .major⟩) none .skip)) = some 6600000 := by decide
theorem beforeRevision : annual 2022 (some []) (some .skip) (some .skip) = none := by decide
theorem firstYear : annual 2023 (some []) (some (.only 1950 1)) (some .skip) = some 3600000 := by decide
theorem explicitZero : annual 2026 (some []) (some .skip) (some .skip) = some 0 := by decide
theorem outsideSnapshot : annual 2027 (some []) (some .skip) (some .skip) = none := by decide
theorem unknownChildren : annual 2025 none (some .skip) (some .skip) = none := by decide
theorem unknownElder : annual 2025 (some []) none (some .skip) = none := by decide

end CN.PIT.Family
