-- 中国境内登记主体的所得税纳税人识别，排除跨境实体分类冲突及特殊投资安排。
namespace CN.Individual.Subject
inductive Form where
  | personal
  | individualBusiness
  | soleProprietorship
  | partnership
  | company
  | unclear
  deriving DecidableEq
inductive Route where
  | personalReview
  | partnerCIT
  | companyCIT
  | unresolved
  deriving DecidableEq

-- 合伙企业的第二个参数表示本次审查的合伙人是否为自然人。
def route (form : Form) (naturalPartner : Option Bool) : Route :=
  match form with
  | .personal | .individualBusiness | .soleProprietorship => .personalReview
  | .partnership =>
    match naturalPartner with
    | some true => .personalReview
    | some false => .partnerCIT
    | none => .unresolved
  | .company => .companyCIT
  | .unclear => .unresolved

-- 主体为境内公司，股东身份不改变公司自身所得的所得税申报主体。
theorem companyIndependent (p : Option Bool) : route .company p = .companyCIT := rfl
theorem soleIndependent (p : Option Bool) : route .soleProprietorship p = .personalReview := rfl
theorem naturalPartner : route .partnership (some true) = .personalReview := by decide
theorem legalPartner : route .partnership (some false) = .partnerCIT := by decide
theorem partnerUnknown : route .partnership none = .unresolved := by decide
theorem noGuess : route .unclear (some true) = .unresolved := by decide
theorem individualTrade : route .individualBusiness none = .personalReview := by decide
end CN.Individual.Subject
