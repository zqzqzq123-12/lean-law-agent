-- 自然人境外来源的单笔普通非工资所得。仅判国内法征税范围。
-- 年度居民身份可直接使用 CN.PIT.residentStatus 的结果，不用国籍或收款账户代替。
namespace CN.Individual.OverseasScope

structure Prior where
  year : Nat
  days : Option Nat
  longestExit : Option Nat

structure Facts where
  year : Nat
  foreignSource : Option Bool := none
  domicile : Option Bool := none
  resident : Option Bool := none
  foreignPayer : Option Bool := none
  filed : Option Bool := none
  history : List Prior := []

inductive History where
  | invalid | interrupted | continuous | missing
  deriving DecidableEq

inductive Decision where
  | outside | invalid | needSource | needResident | needDomicile
  | needHistory | needPayer | needFiling
  | nonresident | exempt | taxable
  deriving DecidableEq

-- 仅传入此前六年窗口内已核实的年度记录。跨年离境必须先核清年度归属。
private def capacity (y : Nat) : Nat :=
  if y % 400 = 0 ∨ (y % 4 = 0 ∧ y % 100 ≠ 0) then 366 else 365

def validHistory (year : Nat) : List Prior → Bool
  | [] => true
  | p :: ps =>
    decide (2019 ≤ p.year ∧ p.year < year ∧ year ≤ p.year + 6 ∧
      p.days.getD 0 + p.longestExit.getD 0 ≤ capacity p.year) &&
    !(ps.any fun q => q.year == p.year) && validHistory year ps

-- 任一项足以证明中断。缺少记录不视为零天。
def interrupted (p : Prior) : Bool :=
  p.days.any (fun d => d < 183) || p.longestExit.any (fun n => 30 < n)

def six (year : Nat) (ps : List Prior) : History :=
  if year < 2019 ∨ validHistory year ps = false then .invalid
  else if year < 2025 ∨ ps.any interrupted = true then .interrupted
  else if ps.length = 6 ∧ ps.all (fun p => p.days.isSome && p.longestExit.isSome) = true
    then .continuous
  else .missing

-- 即使无需判断是否已中断，已确认的境内付款人也不满足境外支付条件。
def relief (hist : History) (payer filed : Option Bool) : Decision :=
  if hist = .invalid then .invalid
  else if hist = .continuous ∨ payer = some false then .taxable
  else if hist = .missing then .needHistory
  else if payer = none then .needPayer
  else if filed = some true then .exempt else .needFiling

def explain (f : Facts) : Decision :=
  if f.year < 2019 ∨ f.foreignSource = some false then .outside
  else if f.foreignSource = none then .needSource
  else if f.domicile = some true ∧ f.resident = some false then .invalid
  else if six f.year f.history = .invalid then .invalid
  else if f.domicile = some true then .taxable
  else if f.resident = some false then .nonresident
  else if f.resident = none then .needResident
  else
    let r := relief (six f.year f.history) f.foreignPayer f.filed
    if r = .taxable then .taxable
    else if f.domicile = none then .needDomicile
    else r

def assess (f : Facts) : Option Bool :=
  let r := explain f
  if r = .taxable then some true
  else if r = .nonresident ∨ r = .exempt then some false else none

theorem shortYear (y d : Nat) (exit : Option Nat) (h : d < 183) :
    interrupted ⟨y, some d, exit⟩ = true := by
  change (decide (d < 183) || _) = true
  rw [decide_eq_true h]
  rfl

theorem overThirty (y n : Nat) (d : Option Nat) (h : 30 < n) :
    interrupted ⟨y, d, some n⟩ = true := by
  change (d.any (fun t => t < 183) || decide (30 < n)) = true
  rw [decide_eq_true h]
  exact Bool.or_true _

theorem oneBreak (year : Nat) (rows : List Prior)
    (start : 2019 ≤ year) (ok : validHistory year rows = true)
    (known : rows.any interrupted = true) : six year rows = .interrupted := by
  unfold six
  rw [ite_eq_right (show ¬ (year < 2019 ∨ validHistory year rows = false) from
    fun h => h.elim (Nat.not_lt_of_ge start) (fun bad => Bool.noConfusion (ok.symm.trans bad)))]
  exact ite_eq_left (Or.inr known)

theorem noReliefAfterSix (p f : Option Bool) : relief .continuous p f = .taxable := by rfl

theorem domesticPayment (h : History) (f : Option Bool) (valid : h ≠ .invalid) :
    relief h (some false) f = .taxable := by
  unfold relief
  rw [ite_eq_right valid]
  exact ite_eq_left (Or.inr rfl)

theorem missingFiling (f : Option Bool) (h : f ≠ some true) :
    relief .interrupted (some true) f = .needFiling := by
  change (if f = some true then Decision.exempt else Decision.needFiling) = .needFiling
  exact ite_eq_right h

theorem earlyYears (y : Nat) (lo : 2019 ≤ y) (hi : y < 2025) :
    six y [] = .interrupted := by
  unfold six
  rw [ite_eq_right (show ¬ (y < 2019 ∨ validHistory y [] = false) from
    fun h => h.elim (Nat.not_lt_of_ge lo) (fun bad => Bool.noConfusion (show true = false from bad)))]
  exact ite_eq_left (Or.inl hi)

theorem atBothLimits : interrupted ⟨2024, some 183, some 30⟩ = false := by decide

theorem firstFullWindow :
    six 2025 ([2019,2020,2021,2022,2023,2024].map
      fun y => ⟨y, some 183, some 30⟩) = .continuous := by decide

theorem partialBreak :
    assess {
      year := 2026, foreignSource := some true, resident := some true,
      domicile := some false, history := [⟨2024, none, some 31⟩],
      foreignPayer := some true, filed := some true} = some false := by decide

theorem insufficient :
    explain {
      year := 2025, foreignSource := some true, resident := some true,
      domicile := some false, history := [⟨2024, some 183, none⟩],
      foreignPayer := some true, filed := some true} = .needHistory := by decide

theorem currentRejected :
    six 2025 [⟨2025, some 183, some 31⟩] = .invalid := by decide

theorem duplicate :
    six 2026 [⟨2024, none, some 31⟩, ⟨2024, some 300, none⟩] = .invalid := by decide

theorem abroadNonresident :
    explain {
      year := 2025, foreignSource := some true, resident := some false} =
      .nonresident := by decide

theorem withDomicile :
    assess {
      year := 2025, foreignSource := some true, domicile := some true} =
      some true := by decide

theorem noAccountShortcut :
    assess {
      year := 2024, domicile := some false, resident := some true,
      foreignPayer := some true, filed := some true} = none := by decide

-- 两部门答记者问的年度对照。用 31 天作为足以确认中断的边界测试，
-- 不将其解释为当事人的实际离境日数。以已备案、境外来源及付款为前提。
private def illustration (year : Nat) (rows : List Prior) : Facts := {
  year := year, foreignSource := some true, domicile := some false, resident := some true,
  foreignPayer := some true, filed := some true, history := rows }

theorem officialWindow :
    assess (illustration 2024 []) = some false ∧
    assess (illustration 2025 ([2019,2020,2021,2022,2023,2024].map
      fun y => ⟨y, some (capacity y), some 0⟩)) = some true ∧
    assess (illustration 2026 [⟨2025, none, some 31⟩]) = some false := by decide

end CN.Individual.OverseasScope
