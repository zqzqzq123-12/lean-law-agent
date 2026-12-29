-- 2026 年起，单一境内行为。事实均针对被审查的个人，已核清所在地、税目与适用版本。
namespace CN.Individual.Resources

inductive Need where
  | period | person | activity | relief | basis | rate | rounding
  deriving DecidableEq, Repr

inductive Result where
  | notTaxpayer | noLevy | exempt | unitTaxpayer
  | amountFen (fen : Nat)
  | review (reason : Need)
  deriving DecidableEq, Repr

-- 与六税两费规则组合时，仅可传递已核定的计税结果。
def amountOnly : Result → Option Nat
  | .amountFen x => some x
  | .notTaxpayer | .noLevy | .exempt | .unitTaxpayer | .review _ => none

inductive Product where
  | salesValue (salesFen rateBps : Option Nat)
  | salesVolume (quantity fenPerUnit : Option Nat)
  | continuousProduction
  | other

inductive Water where
  | tapOnly | smallDomestic | ownCollectivePond
  | farmWithinQuota (separatelyMeasured : Option Bool)
  | ordinaryDirect (cubicMetres fenPerM3 : Option Nat)
  | other

-- 审批文件是否指名用地人，和被审查者是否为该人是两个问题。
inductive Holder where
  | named (isNamed : Option Bool)
  | unnamed (isApplicant : Option Bool)
  | unapproved (isActualUser : Option Bool)
  | unknown

inductive Home where
  | ordinary | protectedGroup
  | approvedMove (oldSiteM2 : Option Nat)
  | unknown

inductive Land where
  | farmIrrigation
  | ordinary
  | ruralNewOwnHome (limitM2 : Option Nat) (kind : Home)
  | other

inductive Emission where
  | toLawfulTreatment | compliantSolidStorage
  | farmingExceptLargeBreeding
  | airOrWater (equivalents fenPerEquivalent : Option Nat)
  | solid (tonnes fenPerTonne : Option Nat)
  | other

inductive Tobacco where
  | sellerOnly | lawfulBuyingUnit | unclear

inductive Event where
  | mineral (developer : Option Bool) (product : Product)
  | water (useCase : Water)
  | land (holder : Holder) (useCase : Land) (areaM2 fenPerM2 : Option Nat)
  | pollution (operator : Option Bool) (emission : Emission)
  | tobacco (role : Tobacco)
  | unknown

-- 所有输入均为已核定的整单位数量。只在恰好为整分时交付金额，不擅自舍入。
private def productFen (basis rate : Option Nat) (divisor : Nat) : Result :=
  match basis, rate with
  | none, _ | some 0, _ => .review .basis
  | _, none | _, some 0 => .review .rate
  | some n, some r =>
    if 0 < divisor ∧ n * r % divisor = 0 then .amountFen (n * r / divisor)
    else .review .rounding

private def mineralTax : Product → Result
  | .continuousProduction => .noLevy
  | .salesValue sales rate =>
    if rate.getD 0 > 10_000 then .review .rate else productFen sales rate 10_000
  | .salesVolume quantity rate => productFen quantity rate 1
  | .other => .review .activity

private def waterTax : Water → Result
  | .tapOnly => .notTaxpayer
  | .smallDomestic | .ownCollectivePond => .noLevy
  | .farmWithinQuota records =>
    if records = some true then .exempt else .review .relief
  | .ordinaryDirect volume rate => productFen volume rate 1
  | .other => .review .activity

def identifiedHolder : Holder → Option Bool
  | .named person | .unnamed person | .unapproved person => person
  | .unknown => none

-- 限整宗符合当地用地标准的非基本农田。超过标准的宗地不自行拆分。
private def homeTax (area rate limit : Option Nat) (kind : Home) : Result :=
  match area, limit with
  | some n, some cap =>
    if n = 0 then .review .basis
    else if cap < n then .review .relief
    else match kind with
      | .protectedGroup => .exempt
      | .ordinary => productFen (some n) rate 2
      | .approvedMove (some old) =>
        if old = 0 then .review .relief
        else if n ≤ old then .exempt else productFen (some (n - old)) rate 2
      | .approvedMove none | .unknown => .review .relief
  | none, _ => .review .basis
  | _, none => .review .relief

private def landTax (useCase : Land) (area rate : Option Nat) : Result :=
  match useCase with
  | .farmIrrigation => .noLevy
  | .ordinary => productFen area rate 1
  | .ruralNewOwnHome limit kind => homeTax area rate limit kind
  | .other => .review .activity

private def emissionTax : Emission → Result
  | .toLawfulTreatment | .compliantSolidStorage => .noLevy
  | .farmingExceptLargeBreeding => .exempt
  | .airOrWater n rate | .solid n rate => productFen n rate 1
  | .other => .review .activity

private def forPerson (applies : Option Bool) (result : Result) : Result :=
  match applies with
  | none => .review .person
  | some false => .notTaxpayer
  | some true => result

def assess (year : Nat) (event : Event) : Result :=
  if year < 2026 then .review .period
  else match event with
    | .mineral developer product => forPerson developer (mineralTax product)
    | .water useCase => waterTax useCase
    | .land holder useCase area rate => forPerson (identifiedHolder holder) (landTax useCase area rate)
    | .pollution operator emission => forPerson operator (emissionTax emission)
    | .tobacco .sellerOnly => .notTaxpayer
    | .tobacco .lawfulBuyingUnit => .unitTaxpayer
    | .tobacco .unclear => .review .person
    | .unknown => .review .activity

theorem beforeScope (e : Event) : assess 2025 e = .review .period := rfl
theorem unresolvedHasNoAmount (reason : Need) : amountOnly (.review reason) = none := rfl
theorem developerUnclear (p : Product) : assess 2026 (.mineral none p) = .review .person := rfl
theorem nonOperator (e : Emission) :
    assess 2026 (.pollution (some false) e) = .notTaxpayer := rfl
theorem holderUnknown (u : Land) (a r : Option Nat) :
    assess 2026 (.land .unknown u a r) = .review .person := rfl
theorem mineralValue :
    assess 2026 (.mineral (some true) (.salesValue (some 1000000) (some 350))) =
    .amountFen 35000 := by decide
theorem mineralVolume :
    assess 2026 (.mineral (some true) (.salesVolume (some 10) (some 300))) =
    .amountFen 3000 := by decide
theorem noRounding :
    assess 2026 (.mineral (some true) (.salesValue (some 101) (some 350))) =
    .review .rounding := by decide
theorem continued :
    assess 2026 (.mineral (some true) .continuousProduction) = .noLevy := by decide
theorem tap : assess 2026 (.water .tapOnly) = .notTaxpayer := by decide
theorem household : assess 2026 (.water .smallDomestic) = .noLevy := by decide
theorem farmWater : assess 2026 (.water (.farmWithinQuota (some true))) = .exempt := by decide
theorem farmRecords : assess 2026 (.water (.farmWithinQuota none)) = .review .relief := by decide
theorem directWater :
    assess 2026 (.water (.ordinaryDirect (some 120) (some 40))) = .amountFen 4800 := by decide
theorem namedOther :
    assess 2026 (.land (.named (some false)) .ordinary (some 200) (some 1000)) =
    .notTaxpayer := by decide
theorem homeLimit :
    assess 2026 (.land (.unnamed (some true)) (.ruralNewOwnHome (some 100) .ordinary)
      (some 100) (some 2000)) = .amountFen 100000 := by decide
theorem homeExceedsLimit :
    assess 2026 (.land (.named (some true)) (.ruralNewOwnHome (some 100) .ordinary)
      (some 101) (some 2000)) = .review .relief := by decide
theorem moveEqual :
    assess 2026 (.land (.named (some true)) (.ruralNewOwnHome (some 120) (.approvedMove (some 100)))
      (some 100) none) = .exempt := by decide
theorem moveExtra :
    assess 2026 (.land (.named (some true)) (.ruralNewOwnHome (some 120) (.approvedMove (some 100)))
      (some 101) (some 2000)) = .amountFen 1000 := by decide
theorem protectedHome :
    assess 2026 (.land (.named (some true)) (.ruralNewOwnHome (some 100) .protectedGroup)
      (some 100) none) = .exempt := by decide
theorem operatorDirect :
    assess 2026 (.pollution (some true) (.airOrWater (some 12) (some 140))) =
    .amountFen 1680 := by decide
theorem operatorIndirect :
    assess 2026 (.pollution (some true) .toLawfulTreatment) = .noLevy := by decide
theorem operatorMissing :
    assess 2026 (.pollution none (.solid (some 2) (some 500))) = .review .person := by decide
theorem seller : assess 2026 (.tobacco .sellerOnly) = .notTaxpayer := by decide
theorem buyer : assess 2026 (.tobacco .lawfulBuyingUnit) = .unitTaxpayer := by decide
end CN.Individual.Resources
