import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.HorizontalLogCoordinates
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizedBlowupSpreading
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.LevelBlowupSemistable
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

def PowMemOfIsCosupportedInSpan : Prop :=
  ∀ (kk : Type u) [Field kk] (Ks : Type u) [Field Ks] [Algebra kk Ks] (𝒳 : Desingularization.LogRegularModels.Model kk Ks) (𝔍 : Desingularization.LogRegularModels.IdealSheaf kk Ks) (ϖ : Ks),
    Desingularization.LogRegularModels.IsNormalVariety 𝒳 → Desingularization.LogRegularModels.IsCoherentIdeal 𝒳 𝔍 → (∀ S ∈ 𝒳, ϖ ∈ S) →
    Desingularization.LogRegularModels.IsCosupportedIn 𝒳 𝔍 (fun S => Desingularization.LogRegularModels.spanIn S {ϖ}) → ∃ N : ℕ, ∀ n, N ≤ n → ∀ S ∈ 𝒳, ϖ ^ n ∈ 𝔍 S

def MemOfMemNormalizedBlowupOfOneMem : Prop :=
  ∀ (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] (Ks : Type u) [Field Ks] [Algebra kk Ks] (𝒳 : Desingularization.LogRegularModels.Model kk Ks) (𝔍 : Desingularization.LogRegularModels.IdealSheaf kk Ks),
    Desingularization.LogRegularModels.IsNormalVariety 𝒳 → Desingularization.LogRegularModels.IsCoherentIdeal 𝒳 𝔍 → ∀ S ∈ Desingularization.LogRegularModels.normalizedBlowup 𝒳 𝔍,
      (∀ S₀ ∈ 𝒳, Desingularization.LogRegularModels.Dominates S S₀ → (1 : Ks) ∈ 𝔍 S₀) → S ∈ 𝒳

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
