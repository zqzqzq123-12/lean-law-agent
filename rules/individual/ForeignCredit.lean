-- 居民个人，按来源国（地区）逐国处理。所有金额均为人民币分。
namespace CN.Individual.ForeignCredit

structure World where
  comprehensiveIncome : Nat
  comprehensiveTax : Nat
  businessBase : Nat
  businessTax : Nat

structure Local where
  country : Nat
  comprehensiveIncome : Nat
  businessBase : Nat
  classifiedTax : Nat
  paid : Nat

structure Carry where
  country : Nat
  origin : Nat
  balance : Nat
  deriving DecidableEq

-- 分项无收入且全球相应税额为零时贡献为零。不对分以下尾数自行取整。
def share (tax part whole : Nat) : Option Nat :=
  if whole < part then none
  else if whole = 0 then if tax = 0 then some 0 else none
  else if (tax * part) % whole = 0 then some (tax * part / whole)
  else none

def limit (w : World) (c : Local) : Option Nat := do
  let a ← share w.comprehensiveTax c.comprehensiveIncome w.comprehensiveIncome
  let b ← share w.businessTax c.businessBase w.businessBase
  return a + b + c.classifiedTax

def useNow (cap paid : Nat) : Nat := if paid ≤ cap then paid else cap

def eligible (year country : Nat) (b : Carry) : Prop :=
  country = b.country ∧ b.origin < year ∧ year ≤ b.origin + 5

instance (year country : Nat) (b : Carry) : Decidable (eligible year country b) := by
  unfold eligible
  infer_instance

-- 传入已经核实的抵扣次序。不把输入次序解释成法律规定的优先次序。
def checked (year country : Nat) : List Carry → Bool
  | [] => true
  | b :: bs => decide (eligible year country b ∧ 0 < b.balance) &&
    !(bs.any (fun other => other.origin == b.origin)) && checked year country bs

structure Draw where
  used : Nat
  expires : Nat
  next : List Carry
  deriving DecidableEq

-- 仅处理已核对的同国余额。第五年仍可用，年末剩余转入到期项。
def draw (year room : Nat) : List Carry → Draw
  | [] => ⟨0, 0, []⟩
  | b :: bs =>
    let used := useNow room b.balance
    let left := b.balance - used
    let tail := draw year (room - used) bs
    let closing := year = b.origin + 5
    ⟨used + tail.used, (if closing then left else 0) + tail.expires,
      if closing ∨ left = 0 then tail.next else { b with balance := left } :: tail.next⟩

structure Result where
  cap : Nat
  current : Nat
  prior : Nat
  total : Nat
  expires : Nat
  next : List Carry
  deriving DecidableEq

def settle (year country cap paid : Nat) (bs : List Carry) : Result :=
  let now := useNow cap paid
  let past := draw year (cap - now) bs
  let excess := paid - now
  ⟨cap, now, past.used, now + past.used, past.expires,
    if excess = 0 then past.next else past.next ++ [⟨country, year, excess⟩]⟩

def assess (year : Nat) (resident : Option Bool) (world : Option World)
    (source : Option Local) (history : Option (List Carry)) : Option Result := do
  if year < 2019 ∨ resident ≠ some true then none
  else
    let w ← world
    let c ← source
    let bs ← history
    if c.country = 0 ∨ checked year c.country bs = false then none
    else return settle year c.country (← limit w c) c.paid bs

theorem currentBounds (cap paid : Nat) :
    useNow cap paid ≤ cap ∧ useNow cap paid ≤ paid := by
  unfold useNow
  by_cases h : paid ≤ cap
  · rw [ite_eq_left h]
    exact ⟨h, Nat.le_refl _⟩
  · rw [ite_eq_right h]
    exact ⟨Nat.le_refl _, Nat.le_of_not_le h⟩

theorem paidWithinLimit (cap paid : Nat) (h : paid ≤ cap) :
    useNow cap paid = paid := ite_eq_left h

theorem exhaustLimit (cap paid : Nat) (h : cap ≤ paid) :
    useNow cap paid = cap := by
  by_cases k : paid ≤ cap
  · exact Eq.trans (paidWithinLimit cap paid k) (Nat.le_antisymm k h)
  · exact ite_eq_right k

theorem roomBalance (used cap : Nat) (h : used ≤ cap) : used + (cap - used) = cap := by
  induction used generalizing cap with
  | zero => exact Nat.zero_add cap
  | succ n ih =>
    cases cap with
    | zero => exact False.elim (Nat.not_succ_le_zero n h)
    | succ m =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact Eq.trans (Nat.succ_add n (m - n)) (congrArg Nat.succ (ih m (Nat.le_of_succ_le_succ h)))

theorem otherCountryRejected (year country : Nat) (b : Carry) (h : country ≠ b.country) :
    ¬ eligible year country b := fun p => h p.1

theorem noSameYear (year country : Nat) (b : Carry) (h : year ≤ b.origin) :
    ¬ eligible year country b := fun p => Nat.not_lt_of_ge h p.2.1

theorem afterFifth (year country : Nat) (b : Carry) (h : b.origin + 5 < year) :
    ¬ eligible year country b := fun p => Nat.not_le_of_lt h p.2.2

theorem fifthYearAllowed (b : Carry) : eligible (b.origin + 5) b.country b :=
  ⟨rfl, Nat.lt_add_of_pos_right (by decide), Nat.le_refl _⟩

theorem drawWithinRoom (year room : Nat) (bs : List Carry) : (draw year room bs).used ≤ room := by
  induction bs generalizing room with
  | nil => exact Nat.zero_le _
  | cons b bs ih =>
    let x := useNow room b.balance
    exact Nat.le_trans (Nat.add_le_add_left (ih (room - x)) x)
      (Nat.le_of_eq (roomBalance x room (currentBounds room b.balance).1))

theorem totalWithinLimit (year country cap paid : Nat) (bs : List Carry) :
    (settle year country cap paid bs).total ≤ cap :=
  Nat.le_trans (Nat.add_le_add_left (drawWithinRoom year (cap - useNow cap paid) bs)
    (useNow cap paid)) (Nat.le_of_eq (roomBalance _ _ (currentBounds cap paid).1))

theorem noResidence (y : Nat) (w : Option World) (c : Option Local) (bs : Option (List Carry)) :
    assess y (some false) w c bs = none := by
  unfold assess
  exact ite_eq_left (Or.inr (by decide))

theorem separateRatios :
    limit ⟨1000000, 60000, 800000, 40000⟩ ⟨1, 200000, 400000, 5000, 0⟩ =
      some 37000 := by decide

theorem newExcess :
    assess 2025 (some true) (some ⟨50000000, 6058000, 0, 0⟩)
      (some ⟨1, 20000000, 0, 0, 6000000⟩) (some []) =
    some ⟨2423200, 2423200, 0, 2423200, 0, [⟨1, 2025, 3576800⟩]⟩ := by decide

theorem rollingBalances :
    assess 2025 (some true) (some ⟨0, 0, 0, 0⟩)
      (some ⟨1, 0, 0, 20000, 8000⟩) (some [⟨1, 2020, 13000⟩, ⟨1, 2022, 7000⟩]) =
    some ⟨20000, 8000, 12000, 20000, 1000, [⟨1, 2022, 7000⟩]⟩ := by decide

theorem noPooling :
    assess 2025 (some true) (some ⟨0, 0, 0, 0⟩)
      (some ⟨1, 0, 0, 20000, 8000⟩) (some [⟨2, 2023, 9000⟩]) = none := by decide

theorem missingLedger :
    assess 2025 (some true) (some ⟨0, 0, 0, 0⟩)
      (some ⟨1, 0, 0, 20000, 8000⟩) none = none := by decide

theorem duplicateOrigin :
    checked 2025 1 [⟨1, 2023, 1⟩, ⟨1, 2023, 1⟩] = false := by decide

theorem fractionalShare : share 100 1 3 = none := by decide

end CN.Individual.ForeignCredit
