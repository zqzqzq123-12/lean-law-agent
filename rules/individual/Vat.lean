-- 中国大陆 2026、2027 年。金额均为人民币分。外层 none 表示不能据此作结论。
namespace CN.Individual.Vat

-- 身份依增值税法核定，不能据国籍或个税居民身份推断。
inductive Seller where
  | natural | smallBusiness | generalBusiness | overseas | unknown
  deriving DecidableEq

-- 自然人的月度例外与个体户的核定计税期分开。
inductive Period where
  | day | naturalMonthly | month | quarter | unknown
  deriving DecidableEq

-- 已查明为同一适用范围内完整、不重叠的不含税销售额明细。空表不推定为零。
inductive Sales where
  | net (items : List Nat)
  | gross (amount : Nat)
  | incomplete

private def total : Sales → Option Nat
  | .net (x :: xs) => some (x + xs.sum)
  | .net [] | .gross _ | .incomplete => none

def threshold (seller : Seller) (period : Period) : Option Nat :=
  match seller with
  | .natural =>
    match period with
    | .day => some 100_000
    | .naturalMonthly => some 10_000_000
    | .month | .quarter | .unknown => none
  | .smallBusiness =>
    match period with
    | .day => some 100_000
    | .month => some 10_000_000
    | .quarter => some 30_000_000
    | .naturalMonthly | .unknown => none
  | .generalBusiness | .overseas | .unknown => none

inductive Treatment where
  | ordinary | waiveExemption | waiveReduction | waiveBoth
  | ownUsed | selfProducedFarm
  | realEstate | landRight | mixed | unknown

-- 仅在全部交易待遇一致时使用。零表示免税结果，并非增值税零税率。
private def chargePercent (seller : Seller) (limit amount : Nat) : Treatment → Option Nat
  | .ordinary => if amount < limit then some 0 else some 1
  | .waiveExemption => if amount < limit then some 1 else none
  | .waiveReduction => if amount < limit then none else some 3
  | .waiveBoth => if amount < limit then some 3 else none
  | .ownUsed => if seller = .natural then some 0 else none
  | .selfProducedFarm => some 0
  | .realEstate | .landRight | .mixed | .unknown => none

private def exactFen (n d : Nat) : Option Nat :=
  if 0 < d ∧ n % d = 0 then some (n / d) else none

-- 返回起征点、全部销售额、实际征收百分数、可精确表示为整分的税额。
def assess (year : Nat) (seller : Seller) (period : Period)
    (sales : Sales) (treatment : Treatment) : Option (Nat × Nat × Nat × Option Nat) := do
  if 2026 ≤ year ∧ year ≤ 2027 then
    let limit ← threshold seller period
    let amount ← total sales
    let pct ← chargePercent seller limit amount treatment
    some (limit, amount, pct, exactFen (amount * pct) 100)
  else none

-- 2026 年第 28 号公告。单一境内购买单位同日七类服务合计，与个人全天合计分开。
inductive Payment where
  | coveredUnpaid | coveredExempt | coveredAlreadyPaid
  | outside | unknown

inductive Duty where
  | outsideMeasure | reportOnly | withholdAndReport
  deriving DecidableEq

def withholding (year month : Nat) (seller : Seller) (period : Period)
    (payment : Payment) (singleBuyerDay : Sales) : Option Duty := do
  if 2026 ≤ year ∧ year ≤ 2027 ∧ 1 ≤ month ∧ month ≤ 12 then
    let _ ← threshold seller period
    if year = 2026 ∧ month < 11 then some .outsideMeasure
    else if seller = .natural ∧ period = .day then
      match payment with
      | .outside => some .outsideMeasure
      | .unknown => none
      | .coveredExempt | .coveredAlreadyPaid => some .reportOnly
      | .coveredUnpaid =>
          let amount ← total singleBuyerDay
          if amount < 100_000 then some .reportOnly else some .withholdAndReport
    else some .outsideMeasure
  else none

inductive Place where
  | city | countyOrTown | other | unknown

-- 单一来源。domestic 仅限已扣除直接减免后的简易计税增值税和消费税，
-- 无免抵、留抵退税调整。进口和境外销售的排除项不得混作境内两税。
inductive TaxSource where
  | domestic (vat consumption : Nat)
  | importedGoods | offshoreServicesOrIntangibles | unknown

def cityBase : TaxSource → Option Nat
  | .domestic vat consumption => some (vat + consumption)
  | .importedGoods | .offshoreServicesOrIntangibles => some 0
  | .unknown => none

private def cityPercent : Place → Option Nat
  | .city => some 7
  | .countyOrTown => some 5
  | .other => some 1
  | .unknown => none

-- 前两项是税基及法定税率百分数。第三项是先减其他优惠、再享受六税两费减半的税额。
def cityTax (year : Nat) (seller : Seller) (place : Place) (source : TaxSource)
    (otherCityRelief : Option Nat) : Option (Nat × Nat × Option Nat) := do
  if 2026 ≤ year ∧ year ≤ 2027 ∧ (seller = .natural ∨ seller = .smallBusiness) then
    let base ← cityBase source
    let pct ← cityPercent place
    let relief ← otherCityRelief
    if relief * 100 ≤ base * pct then
      some (base, pct, exactFen (base * pct - relief * 100) 200)
    else none
  else none

theorem belowExempt (seller : Seller) (limit amount : Nat) (h : amount < limit) :
    chargePercent seller limit amount .ordinary = some 0 := by
  exact ite_eq_left h

theorem reachedReduced (seller : Seller) (limit amount : Nat) (h : limit ≤ amount) :
    chargePercent seller limit amount .ordinary = some 1 := by
  exact ite_eq_right (Nat.not_lt_of_ge h)

theorem noSubjectNoThreshold (p : Period) : threshold .unknown p = none := by
  cases p <;> rfl

theorem grossStops (n : Nat) (t : Treatment) :
    assess 2026 .natural .day (.gross n) t = none := by rfl

theorem bothTaxesCount (v c : Nat) : cityBase (.domestic v c) = some (v + c) := by rfl

theorem paidRequiresReport (s : Sales) :
    withholding 2026 11 .natural .day .coveredAlreadyPaid s = some .reportOnly := by rfl

theorem dailyBelow :
    assess 2026 .natural .day (.net [99_999]) .ordinary =
      some (100_000, 99_999, 0, some 0) := by decide
theorem combineDay :
    assess 2026 .natural .day (.net [40_000, 60_000]) .ordinary =
      some (100_000, 100_000, 1, some 1_000) := by decide
theorem fullAmount :
    assess 2027 .smallBusiness .month (.net [10_000_100]) .ordinary =
      some (10_000_000, 10_000_100, 1, some 100_001) := by decide
theorem exactQuarter :
    assess 2027 .smallBusiness .quarter (.net [30_000_000]) .ordinary =
      some (30_000_000, 30_000_000, 1, some 300_000) := by decide
theorem monthlyException :
    assess 2026 .natural .naturalMonthly (.net [100_000]) .ordinary =
      some (10_000_000, 100_000, 0, some 0) := by decide
theorem noRounding :
    assess 2026 .natural .day (.net [100_001]) .ordinary =
      some (100_000, 100_001, 1, none) := by decide
theorem waived :
    assess 2026 .smallBusiness .quarter (.net [20_000]) .waiveBoth =
      some (30_000_000, 20_000, 3, some 600) := by decide
theorem usedGoods :
    assess 2026 .natural .day (.net [200_000]) .ownUsed =
      some (100_000, 200_000, 0, some 0) ∧
    assess 2026 .smallBusiness .month (.net [200_000]) .ownUsed = none := by decide
theorem scopeStops :
    assess 2025 .natural .day (.net [200_000]) .ordinary = none ∧
    assess 2028 .natural .day (.net [200_000]) .ordinary = none ∧
    assess 2026 .natural .quarter (.net [200_000]) .ordinary = none ∧
    assess 2026 .generalBusiness .month (.net [200_000]) .ordinary = none ∧
    assess 2026 .natural .day (.net [200_000]) .realEstate = none ∧
    assess 2026 .natural .day (.net [200_000]) .landRight = none := by decide
theorem withholdingChange :
    withholding 2026 10 .natural .day .coveredUnpaid (.net [100_000]) = some .outsideMeasure ∧
    withholding 2026 11 .natural .day .coveredUnpaid (.net [100_000]) = some .withholdAndReport ∧
    withholding 2026 11 .natural .day .coveredUnpaid (.net [99_999]) = some .reportOnly := by decide
theorem excludedAmounts :
    cityBase .importedGoods = some 0 ∧ cityBase .offshoreServicesOrIntangibles = some 0 := by decide
theorem cityRates :
    cityTax 2026 .natural .city (.domestic 80_000 20_000) (some 0) = some (100_000, 7, some 3_500) ∧
    cityTax 2027 .smallBusiness .countyOrTown (.domestic 80_000 20_000) (some 0) =
      some (100_000, 5, some 2_500) ∧
    cityTax 2027 .smallBusiness .other (.domestic 80_000 20_000) (some 0) =
      some (100_000, 1, some 500) := by decide
theorem stackedCityRelief :
    cityTax 2026 .natural .city (.domestic 100_000 0) (some 1_000) = some (100_000, 7, some 3_000) ∧
    cityTax 2026 .natural .city (.domestic 100_000 0) (some 7_001) = none := by decide

end CN.Individual.Vat
