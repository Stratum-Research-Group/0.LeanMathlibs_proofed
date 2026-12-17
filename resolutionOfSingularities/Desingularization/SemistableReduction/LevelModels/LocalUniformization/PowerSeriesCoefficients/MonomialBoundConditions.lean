import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.BallFamilies
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CodimensionBlowupConditions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CodimensionRankConditions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

def MonomialValuationBound : Prop := ∀ (A : LocalizedFrame vk), A.CodimLE 0 → ∀ s J, A.IsStableIdeal s → A.IsStableIdeal J → ∀ w ∈ A.F.tube A.variety, ∀ R,
  IsCenterOnModel A.F s w R → HasLogCoordinates A.boundaryIdeal R → ∀ MI : IdealSheaf vk A.K, A.F.IsAdmissibleIdeal {R ∈ normalizedBlowup A.variety s | HasLogCoordinates A.boundaryIdeal R} MI →
  (∀ R' ∈ {R ∈ normalizedBlowup A.variety s | HasLogCoordinates A.boundaryIdeal R}, IsLogDerivativeClosure A.boundaryIdeal (pullback A.variety J) MI R' ∧ IsMonomialIdeal A.boundaryIdeal MI R') →
  ∀ μ ∈ MI R ∩ monomials A.boundaryIdeal R, w.v μ ≤ A.idealNorm J w

def MonomialMemIntegralClosure : Prop := ∀ (A : LocalizedFrame vk), A.CodimLE 0 → ∀ I J, A.IsStableIdeal I → A.IsStableIdeal J → ∀ w ∈ A.F.tube A.variety, ∀ z,
  IsCenterOnModel A.F I w z → HasLogCoordinates A.boundaryIdeal z → ∀ μ ∈ monomials A.boundaryIdeal z, (∀ f ∈ pullback A.variety J z, f / μ ∈ z) →
  HasLogTaylorExpansion A.boundaryIdeal z (fun _ τ => (1 : A.K) ∈ span z {g | ∃ f ∈ pullback A.variety J z, ∃ d, g = coeff d (τ f) / μ}) →
  μ ∈ integralClosureIdeal z (pullback A.variety J z)

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
