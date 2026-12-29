-- 国发〔2018〕41号第十四条。只筛查换购另一套住房时的两项必要条件。
namespace CN.PIT.Mortgage

inductive Question where
  | differentHome    -- 同一纳税人拟就另一套住房申报
  | sameHome         -- 同一住房续扣或转贷
  | premaritalSplit  -- 夫妻婚前各自购房后选择扣除方式
  | unclear
  deriving DecidableEq

inductive Screen where
  | blocked     -- 已知至少一项必要条件不满足
  | passesBoth  -- 仅两项通过，仍需审查其他要件
  | unknown
  | outside
  deriving DecidableEq

def screen (year : Nat) (question : Question)
    (usedOther firstRate : Option Bool) : Screen :=
  if year < 2019 then .outside
  else if question = .unclear then .unknown
  else if question ≠ .differentHome then .outside
  else if usedOther = some true then .blocked
  else if firstRate = some false then .blocked
  else if usedOther = some false ∧ firstRate = some true then .passesBoth
  else .unknown

-- 对任意利率证据（含缺失）及适用年度，已就另一住房享受过扣除足以排除。
theorem usedOtherBlocks (year : Nat) (hy : 2019 ≤ year) (rate : Option Bool) :
    screen year .differentHome (some true) rate = .blocked := by
  unfold screen
  rw [ite_eq_right (Nat.not_lt_of_le hy)]
  rfl

theorem firstRateAlone (year : Nat) (hy : 2019 ≤ year) :
    screen year .differentHome none (some true) = .unknown := by
  unfold screen
  rw [ite_eq_right (Nat.not_lt_of_le hy)]
  rfl

theorem oldPeriod : screen 2018 .differentHome (some true) none = .outside := by decide
theorem firstYear : screen 2019 .differentHome (some false) (some true) = .passesBoth := by decide
theorem repeatClaim : screen 2020 .differentHome (some true) (some true) = .blocked := by decide
theorem otherRate : screen 2021 .differentHome none (some false) = .blocked := by decide
theorem missingRate : screen 2021 .differentHome (some false) none = .unknown := by decide
theorem missingBoth : screen 2021 .differentHome none none = .unknown := by decide
theorem sameHome : screen 2021 .sameHome (some true) (some true) = .outside := by decide
theorem spouses : screen 2021 .premaritalSplit (some true) (some true) = .outside := by decide
theorem unclear : screen 2021 .unclear (some true) (some true) = .unknown := by decide

end CN.PIT.Mortgage
