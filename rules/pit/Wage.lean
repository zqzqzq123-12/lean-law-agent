-- 中国居民个人普通工资薪金预扣。每次输入同一年、同一单位截至本月的累计数，金额为分。
namespace CN.PIT.Wage

-- ordinary 表示已核实执行普通法，不能在特殊方法尚未核实时默认选择。
inductive Method where
  | ordinary
  | first (priorWages priorCumulativeLabor declared : Option Bool)
  | simple (priorMonths priorGross : Option Nat) (sameFromJanuary : Option Bool)
  | unknown

structure Totals where
  gross : Nat
  exempt : Nat
  special : Nat
  additional : Nat
  other : Nat
  relief : Nat
  paid : Nat

-- 在职期间连续且按月汇总。start 是该年在本单位首个任职月，跨年在职从 1 算。
def allowance (year month start : Nat) (method : Method) : Option Nat :=
  if 2019 ≤ year ∧ 1 ≤ start ∧ start ≤ month ∧ month ≤ 12 then
    match method with
    | .ordinary => some ((month - start + 1) * 500_000)
    | .first wages labor declared =>
      if (2020 < year ∨ (year = 2020 ∧ 7 ≤ start)) ∧
          wages = some false ∧ labor = some false ∧ declared = some true
      then some (month * 500_000) else none
    | .simple months gross same => do
      let g ← gross
      if 2021 ≤ year ∧ start = 1 ∧ months = some 12 ∧ g ≤ 6_000_000 ∧ same = some true
      then some 6_000_000 else none
    | .unknown => none
  else none

def taxable (t : Totals) (basic : Nat) : Nat :=
  t.gross - (t.exempt + basic + t.special + t.additional + t.other)

-- 国家税务总局公告2018年第61号附件预扣率表一，内部按百分之一分计算。
def tax100 (base : Nat) : Nat :=
  if base ≤ 3_600_000 then base * 3
  else if base ≤ 14_400_000 then base * 10 - 25_200_000
  else if base ≤ 30_000_000 then base * 20 - 169_200_000
  else if base ≤ 42_000_000 then base * 25 - 319_200_000
  else if base ≤ 66_000_000 then base * 30 - 529_200_000
  else if base ≤ 96_000_000 then base * 35 - 859_200_000
  else base * 45 - 1_819_200_000

-- 减免和已预扣额抵足时本期预扣为零，不能据此在当月退款。
def current (tax relief paid : Nat) : Nat := tax - (relief + paid)

-- 返回累计税基、累计减免前税额、当月应预扣额。paid 仅含本单位此前月份已依法预扣数。
def assess (year month start : Nat) (resident : Option Bool) (method : Method)
    (totals : Option Totals) : Option (Nat × Nat × Nat) := do
  if resident = some true then
    let basic ← allowance year month start method
    let t ← totals
    if t.exempt ≤ t.gross ∧ (month ≠ start ∨ t.paid = 0) then
      let base := taxable t basic
      let scaled := tax100 base
      if scaled % 100 = 0 then
        let tax := scaled / 100
        some (base, tax, current tax t.relief t.paid)
      else none
    else none
  else none

theorem ordinaryMonths (year month start : Nat) (valid : 2019 ≤ year)
    (first : 1 ≤ start) (continuous : start ≤ month) (last : month ≤ 12) :
    allowance year month start .ordinary = some ((month - start + 1) * 500_000) := by
  unfold allowance
  rw [ite_eq_left (And.intro valid (And.intro first (And.intro continuous last)))]

theorem newUnit (year start : Nat) (valid : 2019 ≤ year) (first : 1 ≤ start)
    (last : start ≤ 12) : allowance year start start .ordinary = some 500_000 := by
  rw [ordinaryMonths year start start valid first (Nat.le_refl start) last, Nat.sub_self]

theorem firstVerified (year month start : Nat) (valid : 2020 < year)
    (first : 1 ≤ start) (continuous : start ≤ month) (last : month ≤ 12) :
    allowance year month start (.first (some false) (some false) (some true)) =
      some (month * 500_000) := by
  have old := Nat.le_trans (by decide : 2019 ≤ 2020) (Nat.le_of_lt valid)
  unfold allowance
  rw [ite_eq_left (And.intro old (And.intro first (And.intro continuous last)))]
  exact ite_eq_left ⟨Or.inl valid, rfl, rfl, rfl⟩

theorem simpleVerified (year month gross : Nat) (valid : 2021 ≤ year)
    (first : 1 ≤ month) (last : month ≤ 12) (low : gross ≤ 6_000_000) :
    allowance year month 1 (.simple (some 12) (some gross) (some true)) = some 6_000_000 := by
  have old := Nat.le_trans (by decide : 2019 ≤ 2021) valid
  unfold allowance
  rw [ite_eq_left (And.intro old (And.intro (Nat.le_refl 1) (And.intro first last)))]
  change (if 2021 ≤ year ∧ 1 = (1 : Nat) ∧ some (12 : Nat) = some 12 ∧
      gross ≤ 6_000_000 ∧ some true = some true then some 6_000_000 else none) = _
  exact ite_eq_left ⟨valid, rfl, rfl, low, rfl⟩

theorem firstRate (base : Nat) (within : base ≤ 3_600_000) : tax100 base = base * 3 := by
  unfold tax100
  exact ite_eq_left within

theorem secondRate (base : Nat) (over : 3_600_000 < base) (within : base ≤ 14_400_000) :
    tax100 base = base * 10 - 25_200_000 := by
  unfold tax100
  rw [ite_eq_right (Nat.not_le_of_lt over), ite_eq_left within]

theorem noRefundNow (tax relief paid : Nat) (covered : tax ≤ relief + paid) :
    current tax relief paid = 0 := by
  exact Nat.le_antisymm (Nat.le_trans (Nat.sub_le_sub_right covered (relief + paid))
    (Nat.le_of_eq (Nat.sub_self _))) (Nat.zero_le _)

theorem morePaidNeverRaisesDue (tax relief a b : Nat) (le : a ≤ b) :
    current tax relief b ≤ current tax relief a := by
  have h := Nat.add_le_add_left le relief
  unfold current
  generalize relief + a = x at h ⊢
  generalize relief + b = y at h ⊢
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih =>
    exact Nat.le_trans (Nat.pred_le _) ih

theorem nonresident (year month start : Nat) (m : Method) (t : Option Totals) :
    assess year month start (some false) m t = none := by rfl

theorem mayChange :
    allowance 2019 5 5 .ordinary = some 500_000 ∧
    allowance 2019 6 5 .ordinary = some 1_000_000 := by decide

-- 江苏税务2019年案例，月薪16000元，月专项扣除2500元，月专项附加扣除3000元。
theorem jiangsuJuly :
    assess 2019 7 1 (some true) .ordinary
      (some ⟨11_200_000, 0, 1_750_000, 2_100_000, 0, 0, 99_000⟩) =
      some (3_850_000, 133_000, 34_000) := by decide

theorem jiangsuDecember :
    assess 2019 12 1 (some true) .ordinary
      (some ⟨19_200_000, 0, 3_000_000, 3_600_000, 0, 0, 353_000⟩) =
      some (6_600_000, 408_000, 55_000) := by decide

theorem notMonthlyRate :
    assess 2019 7 1 (some true) .ordinary
      (some ⟨11_200_000, 0, 1_750_000, 2_100_000, 0, 0, 99_000⟩) ≠
      some (3_850_000, 133_000, 16_500) := by decide

theorem reliefAndPrior :
    assess 2026 2 1 (some true) .ordinary
      (some ⟨3_000_000, 100_000, 300_000, 200_000, 100_000, 4_000, 15_000⟩) =
      some (1_300_000, 39_000, 20_000) := by decide

theorem paidExceedsTarget :
    assess 2026 2 1 (some true) .ordinary
      (some ⟨1_200_000, 0, 0, 0, 0, 0, 15_000⟩) = some (200_000, 6_000, 0) := by decide

theorem firstJuly :
    allowance 2020 7 7 (.first (some false) (some false) (some true)) = some 3_500_000 ∧
    allowance 2020 6 6 (.first (some false) (some false) (some true)) = none := by decide

theorem priorJobOrLabor :
    allowance 2026 9 9 (.first (some true) (some false) (some true)) = none ∧
    allowance 2026 9 9 (.first (some false) (some true) (some true)) = none := by decide

theorem simpleJanuary :
    assess 2021 1 1 (some true) (.simple (some 12) (some 5_000_000) (some true))
      (some ⟨1_000_000, 0, 0, 0, 0, 0, 0⟩) = some (0, 0, 0) := by decide

theorem simpleNovember :
    assess 2021 11 1 (some true) (.simple (some 12) (some 5_000_000) (some true))
      (some ⟨8_800_000, 0, 2_200_000, 0, 0, 0, 0⟩) =
      some (600_000, 18_000, 18_000) := by decide

theorem simpleBoundary :
    allowance 2026 1 1 (.simple (some 12) (some 6_000_000) (some true)) = some 6_000_000 ∧
    allowance 2026 1 1 (.simple (some 12) (some 6_000_001) (some true)) = none := by decide

theorem simpleContinuity :
    allowance 2021 1 1 (.simple (some 10) (some 5_400_000) (some true)) = none ∧
    allowance 2021 3 3 (.simple (some 12) (some 5_400_000) (some false)) = none := by decide

theorem unconfirmedMethod :
    allowance 2026 8 8 .unknown = none ∧
    allowance 2026 8 8 (.first none (some false) (some true)) = none ∧
    allowance 2026 1 1 (.simple (some 12) none (some true)) = none := by decide

theorem invalidPeriod :
    allowance 2018 1 1 .ordinary = none ∧ allowance 2026 13 1 .ordinary = none ∧
    allowance 2026 5 6 .ordinary = none ∧ allowance 2026 5 0 .ordinary = none := by decide

theorem priorUnitRejected :
    assess 2026 7 7 (some true) .ordinary
      (some ⟨1_500_000, 0, 0, 0, 0, 0, 35_000⟩) = none := by decide

theorem incompleteData :
    assess 2026 6 1 none .ordinary (some ⟨3_000_000, 0, 0, 0, 0, 0, 0⟩) = none ∧
    assess 2026 6 1 (some true) .ordinary none = none := by decide

theorem fractionalTax :
    assess 2026 1 1 (some true) .ordinary (some ⟨500_001, 0, 0, 0, 0, 0, 0⟩) = none := by decide

end CN.PIT.Wage
