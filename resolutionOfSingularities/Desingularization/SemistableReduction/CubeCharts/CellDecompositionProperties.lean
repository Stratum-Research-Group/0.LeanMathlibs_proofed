import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.CubeDecompositionDefs
import Desingularization.SemistableReduction.SeriesFamilies.BallPresentations
import Desingularization.SemistableReduction.LocalDominatingModels.NormCalculus
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalStructure
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.CellDecompositionExists
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def ExistsHomogeneousSncChart : Prop := ∀ (A₀ Ac : LocalizedFrame k) (ι : Type) [Fintype ι] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K)
  (Ξ₁ : Desingularization.LogRegularModels.IdealSheaf k Ac.K) (ζ : Ac.Point) (x : Subalgebra k Ac.K),
  IsCube A₀ Ac ic μ (fun _ => 1) → Ac.IsStable Ξ₁ → IsGaussPoint Ac ζ → IsCenterOnNormalizedBlowup Ac.F Ξ₁ ζ x → Desingularization.LogRegularModels.IsRegularWithNormalCrossings Ac.uniformizerIdeal x →
  ∃ C : LogCoordinateSystem ζ, C.R = x ∧ Desingularization.LogRegularModels.radical C.R (Ac.uniformizerIdeal C.R) = Desingularization.LogRegularModels.radical C.R {∏ i, C.x i} ∧
    ∀ a, ∃ g, ∃ n : ι → ℤ, C.coord a = ic g * ∏ b, μ b ^ n b

def FiniteNetBoundedRatios : Prop := ∀ (ι : Type) [Fintype ι] (Q : Set (ι → ℝ)) (Z : Type u) (cen : (ι → ℝ) → Z)
  (E : Z → Finset (ι → ℤ)) (D : ℝ), IsCompact Q → (∀ r ∈ Q, ∀ b, 0 < r b) → 1 < D → (cen '' Q).Finite →
  ∃ T : Finset (ι → ℝ), (↑T ⊆ Q) ∧ ∀ r' ∈ Q, ∃ r ∈ T, cen r = cen r' ∧
    ∀ e ∈ E (cen r), D⁻¹ ≤ ∏ b, (r' b / r b) ^ e b ∧ ∏ b, (r' b / r b) ^ e b ≤ D

def ExistsCoordinateDeformationNotFixing : Prop := ∀ (A : LocalizedFrame k) (Ξ₁ J : Desingularization.LogRegularModels.IdealSheaf k A.K) (ζ : A.Point) (C : LogCoordinateSystem ζ) (m : ℝ),
  A.IsStable Ξ₁ → A.F.IsAdmissibleIdeal A.space J → ζ ∈ A.F.tube A.space → IsLogRegularAtCenterOnBlowup A.F Ξ₁ ζ → IsCenterOnNormalizedBlowup A.F Ξ₁ ζ C.R →
  Desingularization.LogRegularModels.radical C.R (A.uniformizerIdeal C.R) = Desingularization.LogRegularModels.radical C.R {∏ i, C.x i} → 0 < m → m < 1 → A.idealNorm J ζ < ballSup A.F Ξ₁ J m ζ →
  ∃ l, ∀ α : SeriesAlgHom k A.K Unit, C.IsCoordinateTranslation l α → ¬ IsInvariantUnderPolydisc ζ (fun _ => m) α

end Desingularization.SemistableReduction.CubeTranslations.CellDecompositionExists
