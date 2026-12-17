import Desingularization.SemistableReduction.SncBlowups.GaussExtensionRegularity
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.CubeDecompositionDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
end
variable (k : Type u) [Field k]

variable [Desingularization.PerfectBaseField k]
def _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.KeptRegularComesFromStableModel : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (s : Desingularization.LogRegularModels.IdealSheaf k A.K) (η : A.Point) (R : Subalgebra k A.K) (l : List (LocalPresentation k A.K)) (p : A.K)
  (C : LogCoordinateSystem η), A.IsStable s → η.R = ⊤ → IsCenterOnNormalizedBlowup A.F s η R → A.c.IsPresentationWordAt R l → A.uniformizerIdeal R = Desingularization.LogRegularModels.spanIn R {p} → C.HasMonomialDenominators R → C.IsMonomial p →
  p / ∏ i, C.x i ∈ C.R → (∀ q ∈ l, C.PreservesChart q.τ) →
  ∃ I, A.IsStable I ∧ ∃ ξ, IsCenterOnNormalizedBlowup A.F I η ξ ∧ Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal ξ ∧ Desingularization.LogRegularModels.Dominates ξ R
end Desingularization.SemistableReduction.SingularLocusIdeals
