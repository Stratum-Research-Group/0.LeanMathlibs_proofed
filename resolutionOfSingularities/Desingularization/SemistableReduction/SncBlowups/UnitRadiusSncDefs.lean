import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SncBlowups.GaussPointPrincipalizationDefs
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]
def UnitRadiusSncOfLocalization : Prop :=
  (∀ (A : LocalizedFrame k) (I I' : Desingularization.LogRegularModels.IdealSheaf k A.K) (F' : Desingularization.LogRegularModels.TorusInvariantPair k A.K A.j) (c' : PresentationChain F' F'.X) (pp : IsPrincipalUniformizer F'), A.IsStable I →
    Cubes.IsFrameLocalization A.F F' A.c c' I' → BirationalAlgebra.LiesOver (Desingularization.LogRegularModels.normalizedBlowup A.space I') (Desingularization.LogRegularModels.normalizedBlowup A.space I) →
    (∀ R' ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I', ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I, Desingularization.LogRegularModels.Dominates R' R → Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.uniformizerIdeal R') → SncWhereRadiusUnit (withFrame A F' c' pp)) ∧
  ∀ (A : LocalizedFrame k) (F' : Desingularization.LogRegularModels.TorusInvariantPair k A.K A.j) (c' : PresentationChain F' F'.X) (pp : IsPrincipalUniformizer F'), SncWhereRadiusUnit A →
    Cubes.IsFrameLocalization A.F F' A.c c' oneIdeal → SncWhereRadiusUnit (withFrame A F' c' pp)
end Desingularization.SemistableReduction.SingularLocusIdeals
