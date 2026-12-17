import Desingularization.SemistableReduction.SeriesFamilies.CodimZeroConditions
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CodimensionConditions
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.StableBlowupCodimConditions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.MonomialValuationLeNorm : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k), A.CodimLE 0 → ∀ s J, A.IsStable s → A.IsStable J → ∀ w ∈ A.F.tube A.space, ∀ R,
  IsCenterOnNormalizedBlowup A.F s w R → Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal R → ∀ MI : Desingularization.LogRegularModels.IdealSheaf k A.K, A.F.IsAdmissibleIdeal {R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s | IsLogRegular A.uniformizerIdeal R} MI →
  (∀ R' ∈ {R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s | IsLogRegular A.uniformizerIdeal R}, IsTaylorCoeffIdeal A.uniformizerIdeal (Desingularization.LogRegularModels.pullback A.space J) MI R' ∧ Desingularization.LogRegularModels.IsMonomialIdeal A.uniformizerIdeal MI R') →
  ∀ μ ∈ MI R ∩ Desingularization.LogRegularModels.monomials A.uniformizerIdeal R, w.v μ ≤ A.idealNorm J w

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.MonomialMemIntegralClosure : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k), A.CodimLE 0 → ∀ I J, A.IsStable I → A.IsStable J → ∀ w ∈ A.F.tube A.space, ∀ z,
  IsCenterOnNormalizedBlowup A.F I w z → Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal z → ∀ μ ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal z, (∀ f ∈ Desingularization.LogRegularModels.pullback A.space J z, f / μ ∈ z) →
  HasLogTaylorExpansion A.uniformizerIdeal z (fun _ τ => (1 : A.K) ∈ Desingularization.LogRegularModels.spanIn z {g | ∃ f ∈ Desingularization.LogRegularModels.pullback A.space J z, ∃ d, g = coeff d (τ f) / μ}) →
  μ ∈ Desingularization.LogRegularModels.integralClosureIdeal z (Desingularization.LogRegularModels.pullback A.space J z)

end Desingularization.SemistableReduction.BallFamilies
