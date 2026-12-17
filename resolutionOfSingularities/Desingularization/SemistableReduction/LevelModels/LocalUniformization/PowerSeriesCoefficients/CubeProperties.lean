import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeLifting
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

def CubePullbackStableIdeals : Prop := ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  IsCube A B i v N →
  (∀ J, A.IsStableIdeal J → B.IsStableIdeal (pullbackIdeal i A.variety J)) ∧
  (∀ J, IsCoherentIdealSheaf A.variety J → IsCosupportedIn A.variety J A.F.π → IsCoherentIdealSheaf B.variety (pullbackIdeal i A.variety J) ∧ IsCosupportedIn B.variety (pullbackIdeal i A.variety J) B.F.π) ∧
  (∀ a, B.IsStableIdeal (principalIdeal (v a)) ∧ ∀ R' ∈ B.variety, v a ∈ monomials B.F.π R')

def CubeRestrictionOfPoints : Prop := ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  IsCube A B i v N →
  ∀ u ∈ B.F.tube B.variety, ∃ w ∈ A.F.tube A.variety, IsRestriction i u w ∧ B.idealNorm B.F.π u = A.idealNorm A.F.π w ∧
    (∀ J, IsCoherentIdealSheaf A.variety J → B.idealNorm (pullbackIdeal i A.variety J) u = A.idealNorm J w) ∧
    ∀ s, A.F.IsAdmissibleIdeal A.variety s → ∀ y y', IsCenterOnModel A.F s w y → IsCenterOnModel B.F (pullbackIdeal i A.variety s) u y' → Dominates y' (y.map (i.restrictScalars vk.integer))

def ExistsCubeGaussExtension : Prop := ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  IsCube A B i v N →
  ∀ w ∈ A.F.tube A.variety, ∀ r : ι → ℝ, (∀ a, A.idealNorm A.F.π w ^ N a ≤ r a ∧ r a ≤ 1) →
    ∃ u ∈ B.F.tube B.variety, IsRestriction i u w ∧ ∀ a, u.v (v a) = r a

def CubePreimageInvariantOpen : Prop := ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  IsCube A B i v N →
  ∀ s V, A.F.IsAdmissibleIdeal A.variety s → IsOpenSubspace V (normalizedBlowup A.variety s) → A.F.G.IsCoveredByHomogeneousCharts V → ∀ J', B.F.IsAdmissibleIdeal B.variety J' →
    let V' := {z ∈ normalizedBlowup B.variety (idealMul (pullbackIdeal i A.variety s) J') | ∃ y ∈ V, Dominates z (y.map (i.restrictScalars vk.integer))};
    IsOpenSubspace V' (normalizedBlowup B.variety (idealMul (pullbackIdeal i A.variety s) J')) ∧ B.F.G.IsCoveredByHomogeneousCharts V'

def CubePreservesGood : Prop := ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  IsCube A B i v N → ∀ s, A.F.IsAdmissibleIdeal A.variety s → ∀ u ∈ B.F.tube B.variety, ∀ w, IsRestriction i u w → HasLogCoordinatesAtCenter A.F s w →
  HasLogCoordinatesAtCenter B.F (pullbackIdeal i A.variety s) u

def CubePreservesHasseNormsAndBallSuprema : Prop := ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  IsCube A B i v N → ∀ s, A.F.IsAdmissibleIdeal A.variety s → ∀ u ∈ B.F.tube B.variety, ∀ w, IsRestriction i u w → HasLogCoordinatesAtCenter A.F s w →
  ∀ J, A.F.IsAdmissibleIdeal A.variety J →
    (∀ n, maxTaylorCoeffNorm B.F (pullbackIdeal i A.variety s) (pullbackIdeal i A.variety J) n u = maxTaylorCoeffNorm A.F s J n w) ∧
    ∀ r, 0 ≤ r → r ≤ 1 → supNormOnBall B.F (pullbackIdeal i A.variety s) (pullbackIdeal i A.variety J) r u = supNormOnBall A.F s J r w
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
