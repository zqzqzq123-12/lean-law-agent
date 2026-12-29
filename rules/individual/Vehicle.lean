-- 2024—2027 年逐项核对。只算指定自然人在指定环节的税额，不合计买卖双方。
namespace CN.Individual.Vehicle

-- 分。仅在最后一步约分，避免先截去月税额、吨位、折扣或税率产生的尾数。
def exactFen (n d : Nat) : Option Nat :=
  if 0 < d ∧ n % d = 0 then some (n / d) else none

inductive Acquisition where
  | standard | nevPassenger | nevOther | freightTrailer
  | fuelMotorcycle (ml : Nat)
  | exempt | alreadyTaxed | outside | unknown

-- 应缴税额单位为 1/20 分。基数为已核定的计税价格。
def passengerDue20 (year price : Nat) : Nat :=
  if year ≤ 2025 then
    if price ≤ 30000000 then 0 else 2 * price - 60000000
  else if price ≤ 30000000 then price else 2 * price - 30000000

def charge (price : Option Nat) (formula : Nat → Nat) (divisor : Nat) : Option Nat := do
  let p ← price
  if p = 0 then none else exactFen (formula p) divisor

def purchaseFen (year : Nat) (kind : Acquisition) (price : Option Nat) : Option Nat :=
  match kind with
  | .standard => charge price id 10
  | .nevPassenger => charge price (passengerDue20 year) 20
  | .nevOther => charge price (fun p => if year ≤ 2025 then 0 else p) 20
  | .freightTrailer => charge price id 20
  | .fuelMotorcycle ml =>
    if ml = 0 then none else if ml ≤ 150 then some 0 else charge price id 10
  | .exempt | .alreadyTaxed | .outside => some 0
  | .unknown => none

-- 下列幅度只是检查省级税额有没有越界，不代替适用省份、年度的具体税额。
def passengerRangeYuan (ml : Nat) : Nat × Nat :=
  if ml ≤ 1000 then (60, 360)
  else if ml ≤ 1600 then (300, 540)
  else if ml ≤ 2000 then (360, 660)
  else if ml ≤ 2500 then (660, 1200)
  else if ml ≤ 3000 then (1200, 2400)
  else if ml ≤ 4000 then (2400, 3600)
  else (3600, 5400)

inductive Asset where
  | passenger (ml : Nat) (provinceAnnualFen : Option Nat)
  | otherVehicle (assessedAnnualFen : Option Nat)
  | motorVessel (netMilliTons : Nat)
  | yacht (millimeters : Nat) (auxiliarySail : Bool)
  | unknown

-- 1/1000 分，普通机动船不含拖船及驳船。游艇长度和净吨位保留三位小数。
def annual1000 (a : Asset) : Option Nat :=
  match a with
  | .passenger ml annual => do
    let amount ← annual
    let (lo, hi) := passengerRangeYuan ml
    if 0 < ml ∧ lo * 100 ≤ amount ∧ amount ≤ hi * 100 then some (amount * 1000) else none
  | .otherVehicle annual => do
    let amount ← annual
    if 0 < amount then some (amount * 1000) else none
  | .motorVessel t =>
    let rate := if t ≤ 200000 then 3 else if t ≤ 2000000 then 4 else if t ≤ 10000000 then 5 else 6
    if t = 0 then none else some (t * rate * 100)
  | .yacht mm sail =>
    let rate := if sail || mm ≤ 10000 then 600 else if mm ≤ 18000 then 900
                else if mm ≤ 30000 then 1300 else 2000
    if 5000 ≤ mm ∧ mm < 90000 then some (mm * rate * 100) else none
  | .unknown => none

inductive Period where
  | fullYear | newlyAcquired (month : Nat) | unknown

def months : Period → Option Nat
  | .fullYear => some 12
  | .newlyAcquired m => if 1 ≤ m ∧ m ≤ 12 then some (13 - m) else none
  | .unknown => none

inductive Holding where
  | liable (asset : Asset) (period : Period) (energyHalf : Option Bool)
  | exempt | pureElectricOrFuelCellPassenger | temporaryEntry
  | settledTransfer | notOwnerOrManager | unknown

def energyAllowed : Asset → Bool
  | .passenger ml _ => decide (ml ≤ 1600)
  | .otherVehicle _ => true
  | .motorVessel _ | .yacht _ _ | .unknown => false

def holdingFen (h : Holding) : Option Nat :=
  match h with
  | .liable a period half => do
    let amount ← annual1000 a
    let count ← months period
    let reduced ← half
    if reduced && !energyAllowed a then none
    else
      -- 国家税务总局公告2013年第42号第三条允许最终税额四舍五入到分。
      let d := if reduced then 24000 else 12000
      some ((amount * count + d / 2) / d)
  | .exempt | .pureElectricOrFuelCellPassenger | .temporaryEntry
  | .settledTransfer | .notOwnerOrManager => some 0
  | .unknown => none

-- 境内零售环节。生产企业直销、进口自用等需另行核实。
inductive Product where
  | passenger (ml : Nat) | lightBus | withoutCylinder
  | motorcycle (ml : Nat) | yacht (millimeters : Nat) | unknown

inductive Retail where
  | domesticBuyer
  | newSale (monthDay : Nat) (product : Product) (priceFen : Option Nat)
      (preReformStock : Option Bool)
  | usedCarSale (monthDay : Nat)
  | selfImport | unknown

def validDate (year md : Nat) : Bool :=
  let m := md / 100
  let d := md % 100
  let last := if m = 2 then (if year = 2024 then 29 else 28)
              else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31
  decide (1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ last)

def revised (year md : Nat) : Bool :=
  decide (2026 ≤ year ∨ (year = 2025 ∧ 720 ≤ md))

def carRate (ml : Nat) : Nat :=
  if ml ≤ 1000 then 1 else if ml ≤ 1500 then 3 else if ml ≤ 2000 then 5
  else if ml ≤ 2500 then 9 else if ml ≤ 3000 then 12 else if ml ≤ 4000 then 25 else 40

-- 基本税率仅在 2027 年新制品零售时计入。旧库存按第31号公告第六条单独识别。
def retailPct (year md : Nat) (product : Product) (price : Nat)
    (preReformStock : Option Bool) : Option Nat := do
  let old ← if year = 2027 then preReformStock else some true
  let extra := if (if revised year md then 90000000 else 130000000) ≤ price then 10 else 0
  -- 改革前库存中的有排量超豪华车不适用一般库存免税。未确认过渡税率时暂不报金额。
  let review := decide (year = 2027 ∧ old = true ∧ extra > 0)
  match product with
  | .passenger ml => if review || ml = 0 then none else some ((if old then 0 else carRate ml) + extra)
  | .lightBus => if review then none else some ((if old then 0 else 5) + extra)
  | .withoutCylinder => if revised year md then some extra else none
  | .motorcycle ml =>
    if year < 2027 ∨ ml = 0 then none
    else some (if old || ml < 250 then 0 else if ml = 250 then 3 else 10)
  | .yacht mm =>
    if year < 2027 ∨ mm = 0 then none
    else some (if old || mm < 5000 then 0 else if mm < 24000 then 10 else 15)
  | .unknown => none

def retailFen (year : Nat) (s : Retail) : Option Nat :=
  match s with
  | .domesticBuyer => some 0
  | .newSale md product amount old => do
    let price ← amount
    if validDate year md && price > 0 then
      let rate ← retailPct year md product price old
      exactFen (price * rate) 100
    else none
  | .usedCarSale md => if validDate year md && revised year md then some 0 else none
  | .selfImport | .unknown => none

inductive Event where
  | purchase (kind : Acquisition) (baseFen : Option Nat)
  | holding (status : Holding)
  | retail (role : Retail)

def taxFen (year : Nat) (event : Event) : Option Nat :=
  if 2024 ≤ year ∧ year ≤ 2027 then
    match event with
    | .purchase kind price => purchaseFen year kind price
    | .holding status => holdingFen status
    | .retail role => retailFen year role
  else none

-- 乘用车优惠临界值。先在精确单位证明分段式，再由入口检查是否有不足分。
theorem earlyExemption (p : Nat) (hp : 0 < p) (bound : p ≤ 30000000) :
    taxFen 2025 (.purchase .nevPassenger (some p)) = some 0 := by
  change (if p = 0 then none else exactFen (passengerDue20 2025 p) 20) = some 0
  rw [ite_eq_right (Nat.ne_of_gt hp)]
  unfold passengerDue20
  rw [ite_eq_left (by decide : 2025 ≤ 2025), ite_eq_left bound]
  rfl

theorem laterHalf (year p : Nat) (hy : 2025 < year) (bound : p ≤ 30000000) :
    passengerDue20 year p = p := by
  unfold passengerDue20
  rw [ite_eq_right (Nat.not_le_of_gt hy), ite_eq_left bound]

theorem laterCap (year p : Nat) (hy : 2025 < year) (bound : 30000000 < p) :
    passengerDue20 year p = 2 * p - 30000000 := by
  unfold passengerDue20
  rw [ite_eq_right (Nat.not_le_of_gt hy), ite_eq_right (Nat.not_le_of_gt bound)]

theorem noRepeat (year : Nat) (price : Option Nat) (hy : 2024 ≤ year ∧ year ≤ 2027) :
    taxFen year (.purchase .alreadyTaxed price) = some 0 := by
  unfold taxFen
  rw [ite_eq_left hy]
  rfl

theorem acquisitionMonthCounts (m : Nat) (hm : 1 ≤ m ∧ m ≤ 12) :
    months (.newlyAcquired m) = some (13 - m) := by
  dsimp only [months]
  rw [ite_eq_left hm]

theorem buyerNotRetailTaxpayer (year : Nat) (hy : 2024 ≤ year ∧ year ≤ 2027) :
    taxFen year (.retail .domesticBuyer) = some 0 := by
  unfold taxFen
  rw [ite_eq_left hy]
  rfl

theorem standard : taxFen 2026 (.purchase .standard (some 40000000)) = some 4000000 := by decide
theorem earlyCap : taxFen 2024 (.purchase .nevPassenger (some 40000000)) = some 1000000 := by decide
theorem halfLimit : taxFen 2026 (.purchase .nevPassenger (some 30000000)) = some 1500000 := by decide
theorem aboveLimit : taxFen 2027 (.purchase .nevPassenger (some 40000000)) = some 2500000 := by decide
theorem unknownRelief : taxFen 2026 (.purchase .unknown (some 40000000)) = none := by decide
theorem nonIntegral : taxFen 2026 (.purchase .standard (some 10000001)) = none := by decide
theorem motorcycleEdge : taxFen 2026 (.purchase (.fuelMotorcycle 150) none) = some 0 := by decide
theorem largeEngine :
    taxFen 2026 (.holding (.liable (.passenger 4001 (some 480000)) (.newlyAcquired 10)
      (some false))) = some 120000 := by decide
theorem rateMissing :
    taxFen 2026 (.holding (.liable (.passenger 4001 none) .fullYear (some false))) = none := by decide
theorem decemberYacht :
    taxFen 2026 (.holding (.liable (.yacht 12000 false) (.newlyAcquired 12)
      (some false))) = some 90000 := by decide
theorem paidTransfer : taxFen 2025 (.holding .settledTransfer) = some 0 := by decide
theorem oldThreshold :
    taxFen 2025 (.retail (.newSale 719 (.passenger 4001) (some 90000000) none)) = some 0 := by decide
theorem newThreshold :
    taxFen 2025 (.retail (.newSale 720 .withoutCylinder (some 90000000) none)) = some 9000000 := by decide
theorem reform :
    taxFen 2027 (.retail (.newSale 101 (.passenger 4001) (some 90000000)
      (some false))) = some 45000000 := by decide
theorem oldInventory :
    taxFen 2027 (.retail (.newSale 101 (.passenger 4001) (some 90000000)
      (some true))) = none := by decide
theorem oldOrdinaryInventory :
    taxFen 2027 (.retail (.newSale 101 (.passenger 4001) (some 80000000)
      (some true))) = some 0 := by decide
theorem unknownInventory :
    taxFen 2027 (.retail (.newSale 101 (.passenger 4001) (some 90000000) none)) = none := by decide
theorem importedSelf : taxFen 2027 (.retail .selfImport) = none := by decide
theorem outsideYears : taxFen 2028 (.purchase .standard (some 40000000)) = none := by decide

end CN.Individual.Vehicle
