open CN.PIT CN.Individual

def taxYear : Nat := 2025
def domicileCN : Option Bool := some false
def domesticResident := residentStatus taxYear domicileCN (some 210) true
def directSale : Option Bool := some true
def abroadHome : Option Bool := some true
def sourceOfSale := ForeignHome.foreignSource taxYear directSale abroadHome

theorem caseResident : domesticResident = some true := by decide
theorem caseForeignSource : sourceOfSale = some true := by decide

-- The six levels below are known. The daily counts inside each level are not.
def priorRow (d e : Nat → Nat) (y : Nat) : OverseasScope.Prior :=
  ⟨y, some (d y), some (e y)⟩

def priorRows (d e : Nat → Nat) : List OverseasScope.Prior :=
  [2024,2023,2022,2021,2020,2019].map (priorRow d e)

theorem caseNoBreak (d e : Nat → Nat) (y : Nat) (hd : 183 ≤ d y) (he : e y ≤ 30) :
    OverseasScope.interrupted (priorRow d e y) = false := by
  change (decide (d y < 183) || decide (30 < e y)) = false
  rw [decide_eq_false (Nat.not_lt_of_ge hd), decide_eq_false (Nat.not_lt_of_ge he)]
  rfl

theorem caseEveryContinuousRecord (d e : Nat → Nat)
    (ok : OverseasScope.validHistory 2025 (priorRows d e) = true)
    (thresholds : ∀ y, 2019 ≤ y → y ≤ 2024 → 183 ≤ d y ∧ e y ≤ 30) :
    OverseasScope.six 2025 (priorRows d e) = .continuous := by
  have safe (y : Nat) (a : 2019 ≤ y) (b : y ≤ 2024) :=
    caseNoBreak d e y (thresholds y a b).1 (thresholds y a b).2
  have intact : (priorRows d e).any OverseasScope.interrupted = false := by
    change (OverseasScope.interrupted (priorRow d e 2024) ||
      (OverseasScope.interrupted (priorRow d e 2023) ||
      (OverseasScope.interrupted (priorRow d e 2022) ||
      (OverseasScope.interrupted (priorRow d e 2021) ||
      (OverseasScope.interrupted (priorRow d e 2020) ||
      (OverseasScope.interrupted (priorRow d e 2019) || false)))))) = false
    rw [safe 2024 (by decide) (by decide), safe 2023 (by decide) (by decide),
        safe 2022 (by decide) (by decide), safe 2021 (by decide) (by decide),
        safe 2020 (by decide) (by decide), safe 2019 (by decide) (by decide)]
    rfl
  unfold OverseasScope.six
  rw [ok, intact]
  rfl

theorem caseEveryLongExit (d e : Nat → Nat)
    (ok : OverseasScope.validHistory 2025 (priorRows d e) = true)
    (exit : e 2024 = 31) :
    OverseasScope.six 2025 (priorRows d e) = .interrupted := by
  apply OverseasScope.oneBreak 2025 _ (by decide) ok
  have cut : OverseasScope.interrupted (priorRow d e 2024) = true :=
    OverseasScope.overThirty 2024 (e 2024) (some (d 2024)) (by rw [exit]; decide)
  change (OverseasScope.interrupted (priorRow d e 2024) ||
    ([2023,2022,2021,2020,2019].map (priorRow d e)).any OverseasScope.interrupted) = true
  rw [cut]
  rfl

-- Representatives for these two proven equivalence classes of valid histories.
def scopeInput (lastExit : Nat) (filing : Option Bool) : OverseasScope.Facts := {
  year := taxYear, domicile := domicileCN, resident := domesticResident,
  foreignSource := sourceOfSale, foreignPayer := some true, filed := filing,
  history := priorRows (fun _ => 183) (fun y => if y = 2024 then lastExit else 30) }

def saleInput (lastExit : Nat) (filing : Option Bool) : ForeignHome.Facts := {
  year := taxYear, direct := directSale, abroad := abroadHome, resident := domesticResident,
  ordinary := some true, inScope := OverseasScope.assess (scopeInput lastExit filing),
  price := .shared 340000000 1 2, cost := .shared 220000000 1 2, fees := .shared 20000000 1 2 }

def mainSale := ForeignHome.assess (saleInput 30 none)
def exemptSale := ForeignHome.assess (saleInput 31 (some true))

theorem caseThirty : OverseasScope.explain (scopeInput 30 none) = .taxable ∧
    OverseasScope.explain (scopeInput 30 (some true)) = .taxable := by decide
theorem caseThirtyOne : OverseasScope.explain (scopeInput 31 (some true)) = .exempt ∧
    OverseasScope.explain (scopeInput 31 none) = .needFiling := by decide

def amountPrice := ForeignHome.allocate (saleInput 30 none).price
def amountCost := ForeignHome.allocate (saleInput 30 none).cost
def amountFees := ForeignHome.allocate (saleInput 30 none).fees
theorem caseSeparateShares : amountPrice = some 170000000 ∧
    amountCost = some 110000000 ∧ amountFees = some 10000000 := by decide
theorem caseTransfer : mainSale = .amount 50000000 10000000 := by decide

def amountGain : Option Nat :=
  match mainSale with
  | .amount b _ => some b
  | .exempt | .fractional _ | .outside | .pending => none
def amountBefore := ForeignHome.taxBeforeCredit mainSale

-- A has zero comprehensive income and business base here. For any consistent
-- worldwide totals both contributions to its cap vanish, even with Chinese wages.
theorem caseZeroShare (tax whole : Nat) (ok : whole = 0 → tax = 0) :
    ForeignCredit.share tax 0 whole = some 0 := by
  unfold ForeignCredit.share
  rw [ite_eq_right (Nat.not_lt_zero whole)]
  by_cases h : whole = 0
  · rw [ite_eq_left h, ite_eq_left (ok h)]
  · rw [ite_eq_right h, Nat.mul_zero, Nat.zero_mod, ite_eq_left rfl]
    cases whole with
    | zero => exact False.elim (h rfl)
    | succ n => rfl'

def countryInput (sale : ForeignHome.Result) : Option ForeignCredit.Local :=
  (ForeignHome.taxBeforeCredit sale).map (fun t => ⟨1, 0, 0, t, 7000000⟩)

def assessed (sale : ForeignHome.Result) (w : ForeignCredit.World) :=
  ForeignCredit.assess taxYear domesticResident (some w) (countryInput sale) (some [])

def normalizedCredit := assessed mainSale ⟨0,0,0,0⟩
theorem caseAnyWorld (w : ForeignCredit.World)
    (hc : w.comprehensiveIncome = 0 → w.comprehensiveTax = 0)
    (hb : w.businessBase = 0 → w.businessTax = 0) :
    assessed mainSale w = normalizedCredit := by
  have invariant : ForeignCredit.limit w ⟨1,0,0,10000000,7000000⟩ = some 10000000 := by
    unfold ForeignCredit.limit
    change (ForeignCredit.share w.comprehensiveTax 0 w.comprehensiveIncome).bind
      (fun x => (ForeignCredit.share w.businessTax 0 w.businessBase).bind
        (fun y => some (x + y + 10000000))) = some 10000000
    rw [caseZeroShare _ _ hc, caseZeroShare _ _ hb]
    rfl
  change (ForeignCredit.limit w ⟨1,0,0,10000000,7000000⟩).bind
    (fun cap => some (ForeignCredit.settle 2025 1 cap 7000000 [])) = normalizedCredit
  rw [invariant]
  rfl

def amountLimit := normalizedCredit.map (fun r => r.cap)
def amountCredit := normalizedCredit.map (fun r => r.total)
def dueHere (before credit : Option Nat) : Option Nat := do
  let b ← before
  let c ← credit
  if c ≤ b then some (b - c) else none
def amountDue := dueHere amountBefore amountCredit
theorem caseCredit : normalizedCredit = some ⟨10000000,7000000,0,7000000,0,[]⟩ ∧
    amountDue = some 3000000 := by decide

-- Only an explicit exemption turns into zero liability. Unknowns remain unknown.
def amountExemptBefore : Option Nat :=
  match exemptSale with
  | .exempt => some 0
  | .amount _ _ | .outside | .pending | .fractional _ => none
def amountExemptCredit : Option Nat :=
  match exemptSale with
  | .exempt => if (countryInput exemptSale).isNone then some 0 else none
  | .amount _ _ | .outside | .pending | .fractional _ => none
def amountExemptDue := dueHere amountExemptBefore amountExemptCredit
theorem caseExclusion : exemptSale = .exempt ∧
    ForeignHome.taxBeforeCredit exemptSale = none ∧
    amountExemptBefore = some 0 ∧ amountExemptCredit = some 0 ∧ amountExemptDue = some 0 := by decide
