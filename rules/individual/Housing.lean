-- 境内普通住房买卖，按各税义务发生月分别调用。金额为分，面积为百分之一平方米。
-- period 只选政策。两项年限各按对应税种的购入和转让日期核定完整周年。
namespace CN.Ind.Housing

inductive Query where
  | sellerVAT (years : Option Nat) (general thresholdMet : Option Bool) (gross : Option Nat)
  | buyerDeed (owned area : Option Nat) (evidence : Option Bool) (net : Option Nat)
  | sellerPIT (years : Option Nat) (onlyHome : Option Bool) (net original fees : Option Nat)

inductive Result where
  | outside                 -- 超出模型，不能推断免税
  | unknown                 -- 缺关键事实
  | invalid                 -- 格式或金额无效
  | exempt                  -- 本项免征
  | noDeedPreference        -- 第三套及以上，另核当地契税
  | checkOriginal           -- 原值资料未核定，核实凭证或主管机关的核定征税处理
  | rate (bp : Nat) (base tax : Option Nat) -- 1 bp = 0.01%，仅返回精确到分的数字
  deriving DecidableEq, Repr

private def exact (n d : Nat) : Option Nat :=
  if n % d = 0 then some (n / d) else none

private def applyRate (bp : Nat) (base : Option Nat) : Result :=
  .rate bp base (base.bind fun n => exact (n * bp) 10_000)

-- 2025年第17号公告。一般纳税人个体工商户排除。未满两年按全额价税分离。
private def vat (years : Option Nat) (general thresholdMet : Option Bool)
    (gross : Option Nat) : Result :=
  if general = some true then .outside
  else if general = none then .unknown
  else if gross = some 0 then .invalid
  else if thresholdMet = some false then .exempt
  else match years with
    | none => .unknown
    | some n =>
      if 2 ≤ n then .exempt
      else if thresholdMet = some true then applyRate 300 (gross.bind fun price => exact (price * 100) 103)
      else .unknown

-- 2024年第16号公告第一条。owned 是本次购买前核定的家庭住房套数。
private def deed (owned area : Option Nat) (evidence : Option Bool) (net : Option Nat) : Result :=
  if area = some 0 ∨ net = some 0 then .invalid
  else match owned with
    | none => .unknown
    | some n =>
      if n ≥ 2 then .noDeedPreference
      else if evidence = some true then
        match area with
        | none => .unknown
        | some a => applyRate (if a ≤ 14_000 then 100 else if n = 0 then 150 else 200) net
      else .unknown

-- 国税发〔2007〕33号第三条。唯一性仅问卖方本人及配偶在同一省级区域内的住房。
def fiveOnly (years : Option Nat) (onlyHome : Option Bool) : Option Bool :=
  if onlyHome = some false then some false
  else match years with
    | none => none
    | some n => if n ≥ 5 then onlyHome else some false

private def pit (years : Option Nat) (onlyHome : Option Bool) (net original fees : Option Nat) : Result :=
  if net = some 0 then .invalid
  else match fiveOnly years onlyHome with
    | none => .unknown
    | some true => .exempt
    | some false =>
      if original = none then .checkOriginal
      else applyRate 2000 (do
        let amount ← net
        let cost ← original
        let expense ← fees
        return amount - cost - expense)

-- subject 是本税项当事人及交易范围已核实的适用性。不得用国籍替代。
def assess (period : Nat) (isHome subject : Option Bool) (query : Query) : Result :=
  if period < 100001 ∨ period > 999912 ∨ period % 100 = 0 ∨ period % 100 > 12 then .invalid
  else if period < 202412 ∨ isHome = some false ∨ subject = some false then .outside
  else if isHome = none ∨ subject = none then .unknown
  else match query with
    | .sellerVAT years general met gross =>
        if period < 202601 then .outside else vat years general met gross
    | .buyerDeed owned area evidence net => deed owned area evidence net
    | .sellerPIT years onlyHome net original fees => pit years onlyHome net original fees

-- 仅按同一笔完整交易且各税核定价格一致时联动。免征时保留全部成交价。
-- 无法整分换算、金额缺失或适用性未定时，需另核发票或计税依据。
def saleNet (period : Nat) (isHome seller : Option Bool) (years : Option Nat)
    (general thresholdMet : Option Bool) (gross : Option Nat) : Option Nat :=
  match assess period isHome seller (.sellerVAT years general thresholdMet gross) with
  | .exempt => gross
  | .rate _ net _ => net
  | .outside => none
  | .unknown => none
  | .invalid => none
  | .noDeedPreference => none
  | .checkOriginal => none

theorem vatFromTwo (n : Nat) (met : Option Bool) (enough : 2 ≤ n) :
    assess 202601 (some true) (some true) (.sellerVAT (some n) (some false) met none) = .exempt := by
  change vat (some n) (some false) met none = _
  unfold vat
  by_cases h : met = some false
  · rw [ite_eq_left h]
    rfl
  · rw [ite_eq_right h]
    change (if 2 ≤ n then Result.exempt else _) = _
    exact ite_eq_left enough

theorem fiveYearsNeedOnly (n : Nat) (sole : Option Bool) (h : 5 ≤ n) :
    fiveOnly (some n) sole = sole := by
  unfold fiveOnly
  by_cases no : sole = some false
  · rw [no]
    rfl
  · rw [ite_eq_right no]
    exact ite_eq_left h

theorem noFiveYears (n : Nat) (sole : Option Bool) (h : n < 5) :
    fiveOnly (some n) sole = some false := by
  unfold fiveOnly
  by_cases no : sole = some false
  · exact ite_eq_left no
  · rw [ite_eq_right no]
    exact ite_eq_right (Nat.not_le_of_lt h)

theorem thirdOrLater (n : Nat) (h : 2 ≤ n) :
    assess 202601 (some true) (some true)
      (.buyerDeed (some n) (some 14000) (some true) none) = .noDeedPreference := by
  change (if n ≥ 2 then Result.noDeedPreference else _) = _
  exact ite_eq_left h

theorem vatOneYear :
    assess 202601 (some true) (some true)
      (.sellerVAT (some 1) (some false) (some true) (some 103000000)) =
    .rate 300 (some 100000000) (some 3000000) := by decide
theorem vatTwoYears :
    assess 202601 (some true) (some true)
      (.sellerVAT (some 2) (some false) none (some 103000000)) = .exempt := by decide
theorem vatPriorPeriod :
    assess 202512 (some true) (some true)
      (.sellerVAT (some 2) (some false) none none) = .outside := by decide
theorem vatExcludedGeneral :
    assess 202601 (some true) (some true)
      (.sellerVAT (some 5) (some true) none none) = .outside := by decide
theorem vatNoDate :
    assess 202601 (some true) (some true)
      (.sellerVAT none (some false) (some true) (some 103000000)) = .unknown := by decide
theorem noSilentRounding :
    saleNet 202601 (some true) (some true) (some 1) (some false)
      (some true) (some 103000001) = none := by decide
theorem noVATDeductedWhenExempt :
    saleNet 202601 (some true) (some true) (some 2) (some false)
      none (some 103000000) = some 103000000 := by decide
theorem linkedTaxBases :
    let net := saleNet 202601 (some true) (some true) (some 1) (some false)
      (some true) (some 103000000)
    assess 202601 (some true) (some true)
      (.buyerDeed (some 1) (some 14000) (some true) net) =
        .rate 100 (some 100000000) (some 1000000) ∧
    assess 202601 (some true) (some true)
      (.sellerPIT (some 1) none net (some 70000000) (some 5000000)) =
        .rate 2000 (some 25000000) (some 5000000) := by decide
theorem deedFirstStart :
    assess 202412 (some true) (some true)
      (.buyerDeed (some 0) (some 14000) (some true) (some 100000000)) =
    .rate 100 (some 100000000) (some 1000000) := by decide
theorem deedBeforeStart :
    assess 202411 (some true) (some true)
      (.buyerDeed (some 0) (some 14000) (some true) (some 100000000)) = .outside := by decide
theorem deedSecondAtLimit :
    assess 202601 (some true) (some true)
      (.buyerDeed (some 1) (some 14000) (some true) none) = .rate 100 none none := by decide
theorem deedFirstAboveLimit :
    assess 202601 (some true) (some true)
      (.buyerDeed (some 0) (some 14001) (some true) (some 100000000)) =
    .rate 150 (some 100000000) (some 1500000) := by decide
theorem deedSecondAboveLimit :
    assess 202601 (some true) (some true)
      (.buyerDeed (some 1) (some 14001) (some true) (some 100000000)) =
    .rate 200 (some 100000000) (some 2000000) := by decide
theorem deedEvidencePending :
    assess 202601 (some true) (some true)
      (.buyerDeed (some 0) (some 14000) none (some 100000000)) = .unknown := by decide
theorem pitFiveOnly :
    assess 202601 (some true) (some true)
      (.sellerPIT (some 5) (some true) none none none) = .exempt := by decide
theorem pitBeforeFive :
    assess 202601 (some true) (some true)
      (.sellerPIT (some 4) (some true) (some 100000000) (some 70000000) (some 5000000)) =
    .rate 2000 (some 25000000) (some 5000000) := by decide
theorem pitFiveNotOnly :
    assess 202601 (some true) (some true)
      (.sellerPIT (some 5) (some false) (some 100000000) (some 70000000) (some 5000000)) =
    .rate 2000 (some 25000000) (some 5000000) := by decide
theorem pitNoGain :
    assess 202601 (some true) (some true)
      (.sellerPIT (some 4) none (some 100000000) (some 110000000) (some 0)) =
    .rate 2000 (some 0) (some 0) := by decide
theorem pitOnlyUnknown :
    assess 202601 (some true) (some true)
      (.sellerPIT (some 5) none (some 100000000) (some 70000000) (some 0)) = .unknown := by decide
theorem pitNoOriginal :
    assess 202601 (some true) (some true)
      (.sellerPIT (some 3) none (some 100000000) none (some 0)) = .checkOriginal := by decide
theorem nonHousing :
    assess 202601 (some false) (some true)
      (.sellerPIT (some 5) (some true) none none none) = .outside := by decide
theorem subjectNotConfirmed :
    assess 202601 (some true) none
      (.buyerDeed (some 0) (some 14000) (some true) (some 100000000)) = .unknown := by decide
theorem badMonth :
    assess 202613 (some true) (some true)
      (.sellerVAT (some 2) (some false) none none) = .invalid := by decide

end CN.Ind.Housing
