-- Continuing education. Annual deductions in fen, not tax credits.
namespace CN.PIT.Education

inductive Study where
  | skip | abroad | parents
  | domestic (prior months : Nat)

inductive Cert where
  | training
  | qualification (issued : Option Nat) (listed : Option Bool)

-- prior counts months already in the same programme's deduction period.
def coveredMonths (prior months : Nat) :=
  if 48 ≤ prior then 0 else if months ≤ 48 - prior then months else 48 - prior

def studyFen (year : Nat) (study : Study) : Option Nat :=
  match study with
  | .skip | .abroad | .parents => some 0
  | .domestic prior months =>
    if prior ≤ (year - 2019) * 12 ∧ months ≤ 12 then
      some (coveredMonths prior months * 40000)
    else none

-- Evaluate the particular certificate only. A known disqualifier suffices.
def certFen (year : Nat) (proof : Cert) : Option Nat :=
  match proof with
  | .training => some 0
  | .qualification issued listed =>
    if listed = some false then some 0
    else match issued with
      | none => none
      | some y =>
        if y = 0 then none
        else if y = year then
          if listed = some true then some 360000 else none
        else some 0

-- One eligible certificate exhausts the yearly allowance.
def vocationalFen (year : Nat) : List Cert → Option Nat
  | [] => some 0
  | c :: rest =>
    let current := certFen year c
    let tail := vocationalFen year rest
    if current = some 360000 ∨ tail = some 360000 then some 360000
    else if current = some 0 ∧ tail = some 0 then some 0 else none

def annual (year : Nat) (study : Option Study) (certs : Option (List Cert)) : Option Nat := do
  if 2022 ≤ year ∧ year ≤ 2026 then
    let s ← study
    let cs ← certs
    let a ← studyFen year s
    let b ← vocationalFen year cs
    return a + b
  else none

theorem remainingCap (prior months : Nat) :
    coveredMonths prior months ≤ 48 - prior :=
  by
    unfold coveredMonths
    by_cases h : 48 ≤ prior
    · rw [ite_eq_left h]
      exact Nat.zero_le _
    · rw [ite_eq_right h]
      by_cases hm : months ≤ 48 - prior
      · rw [ite_eq_left hm]
        exact hm
      · rw [ite_eq_right hm]
        exact Nat.le_refl _

theorem exhausted (prior months : Nat) (h : 48 ≤ prior) :
    coveredMonths prior months = 0 := by
  unfold coveredMonths
  exact ite_eq_left h

theorem overseas (year : Nat) : studyFen year .abroad = some 0 := by rfl

theorem parentChoice (year : Nat) : studyFen year .parents = some 0 := by rfl

theorem ordinaryTraining (year : Nat) : certFen year .training = some 0 := by rfl

theorem notListed (year : Nat) (issued : Option Nat) :
    certFen year (.qualification issued (some false)) = some 0 := by rfl

theorem otherYear (year issued : Nat) (hn : issued ≠ 0) (h : issued ≠ year) :
    certFen year (.qualification (some issued) (some true)) = some 0 := by
  change (if issued = 0 then none else if issued = year then some 360000 else some 0) = some 0
  rw [ite_eq_right hn, ite_eq_right h]

theorem issueYear (year : Nat) (h : year ≠ 0) :
    certFen year (.qualification (some year) (some true)) = some 360000 := by
  change (if year = 0 then none else if year = year then some 360000 else some 0) = some 360000
  rw [ite_eq_right h, ite_eq_left (Eq.refl year)]

theorem lastMonth : annual 2024 (some (.domestic 47 12)) (some []) = some 40000 := by decide

theorem afterLimit : annual 2025 (some (.domestic 48 1)) (some []) = some 0 := by decide

theorem chongqingTraining :
    certFen 2023 (.qualification (some 2023) (some false)) = some 0 := by decide

theorem twoCertificates :
    annual 2025 (some .skip) (some [.qualification (some 2025) (some true),
      .qualification (some 2025) (some true)]) = some 360000 := by decide

theorem bothCategories :
    annual 2025 (some (.domestic 0 12)) (some [.qualification (some 2025) (some true)])
      = some 840000 := by decide

theorem missingProof :
    certFen 2023 (.qualification none (some true)) = none ∧
    certFen 2023 (.qualification (some 2023) none) = none := by decide

theorem absentInputs :
    annual 2023 none (some []) = none ∧ annual 2023 (some .skip) none = none := by decide

theorem impossibleMonths :
    annual 2022 (some (.domestic 37 1)) (some []) = none ∧
    annual 2026 (some (.domestic 0 13)) (some []) = none := by decide

theorem modelDates :
    annual 2021 (some .skip) (some []) = none ∧
    annual 2022 (some (.domestic 0 1)) (some []) = some 40000 ∧
    annual 2026 (some (.domestic 0 1)) (some []) = some 40000 ∧
    annual 2027 (some .skip) (some []) = none := by decide
end CN.PIT.Education
