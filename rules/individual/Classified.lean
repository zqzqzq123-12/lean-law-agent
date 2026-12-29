-- 境内按次计算的四类所得。仅用于已排除特殊政策且允许据实计税的普通情形。
namespace CN.Individual.Classified

-- 单位为人民币分。租赁参数依次为住房优惠适用性、月收入、可扣税费、
-- 可扣转租成本、当次核准扣除的修缮费。转让参数依次为收入、原值、合理费用。
inductive Item where
  | investment (payment : Option Nat)
  | windfall (receipt : Option Nat)
  | rent (housing : Option Bool) (income taxes headRent repairs : Option Nat)
  | transfer (income cost fees : Option Nat)

def percent (amount rate : Nat) : Option Nat :=
  if amount * rate % 100 = 0 then some (amount * rate / 100) else none

def compute (base rate : Nat) : Option (Nat × Nat) := do
  let tax ← percent base rate
  return (base, tax)

-- 每月一次，先扣税费、转租成本、修缮费。余额在 4000 元处两种减除方法一致。
def rentBase (income taxes headRent repairs : Nat) : Option Nat :=
  if repairs ≤ 80_000 then
    let balance := income - taxes - headRent - repairs
    if balance ≤ 400_000 then some (balance - 80_000) else percent balance 80
  else none

-- ordinary 须确认国内征税权、所得分类、计税次数和实际扣除均已核定。
-- 仅允许下列住房租赁税率例外。免税、协定等特殊情况不从本入口计税。
def assess (year : Nat) (ordinary : Option Bool) (item : Item) : Option (Nat × Nat) := do
  if ordinary = some true ∧ 2019 ≤ year then
    match item with
    | .investment payment | .windfall payment => do
      let income ← payment
      compute income 20
    | .transfer income cost fees => do
      let price ← income
      let original ← cost
      let expenses ← fees
      compute (price - original - expenses) 20
    | .rent housing income taxes headRent repairs => do
      let home ← housing
      let collected ← income
      let paid ← taxes
      let rent ← headRent
      let fixed ← repairs
      let base ← rentBase collected paid rent fixed
      compute base (if home then 10 else 20)
  else none

theorem unverifiedExcluded (year : Nat) (item : Item) :
    assess year none item = none := by rfl

theorem specialExcluded (year : Nat) (item : Item) :
    assess year (some false) item = none := by rfl

theorem fullIncome (year amount : Nat) (valid : 2019 ≤ year) :
    assess year (some true) (.investment (some amount)) = compute amount 20 ∧
    assess year (some true) (.windfall (some amount)) = compute amount 20 := by
  unfold assess
  rw [ite_eq_left (And.intro rfl valid)]
  exact ⟨rfl, rfl⟩

theorem repairLimit (income taxes rent repairs : Nat) (h : 80_000 < repairs) :
    rentBase income taxes rent repairs = none := by
  unfold rentBase
  exact ite_eq_right (Nat.not_le_of_lt h)

theorem transferNoGain (year income original fees : Nat) (valid : 2019 ≤ year)
    (loss : income ≤ original) :
    assess year (some true) (.transfer (some income) (some original) (some fees)) = some (0, 0) := by
  have zero : income - original = 0 :=
    Nat.le_antisymm (Nat.le_trans (Nat.sub_le_sub_right loss original)
      (Nat.le_of_eq (Nat.sub_self _))) (Nat.zero_le _)
  unfold assess
  rw [ite_eq_left (And.intro rfl valid)]
  change compute (income - original - fees) 20 = _
  rw [zero, Nat.zero_sub]
  decide

theorem plainReceipts :
    assess 2019 (some true) (.investment (some 500_000)) = some (500_000, 100_000) ∧
    assess 2026 (some true) (.windfall (some 2_000_000)) = some (2_000_000, 400_000) := by decide

theorem transferExample :
    assess 2026 (some true) (.transfer (some 10_000_000) (some 8_000_000) (some 200_000)) =
      some (1_800_000, 360_000) := by decide

theorem rentBoundary :
    rentBase 80_000 0 0 0 = some 0 ∧ rentBase 399_999 0 0 0 = some 319_999 ∧
    rentBase 400_000 0 0 0 = some 320_000 ∧ rentBase 400_005 0 0 0 = some 320_004 := by decide

theorem housingDistinction :
    assess 2026 (some true) (.rent (some true) (some 500_000) (some 0) (some 0) (some 0)) =
      some (400_000, 40_000) ∧
    assess 2026 (some true) (.rent (some false) (some 500_000) (some 0) (some 0) (some 0)) =
      some (400_000, 80_000) := by decide

theorem subletWithRepairs :
    assess 2026 (some true) (.rent (some false) (some 600_000) (some 20_000)
      (some 200_000) (some 80_000)) = some (220_000, 44_000) ∧
    rentBase 600_000 20_000 200_000 80_001 = none := by decide

theorem missingEvidence :
    assess 2026 (some true) (.transfer (some 10_000_000) none (some 0)) = none ∧
    assess 2026 (some true) (.rent none (some 500_000) (some 0) (some 0) (some 0)) = none ∧
    assess 2026 (some true) (.windfall none) = none := by decide

theorem rejectRounding :
    rentBase 400_001 0 0 0 = none ∧
    assess 2026 (some true) (.investment (some 1)) = none := by decide

theorem tooEarly : assess 2018 (some true) (.investment (some 500_000)) = none := by decide

end CN.Individual.Classified
