import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussPointLocalStructure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallPresentation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LogTaylorCalculus
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMapDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsCellDecomposition
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

def ExistsHomogeneousSemistableChart : Prop := ∀ (A₀ Ac : LocalizedFrame vk) (ι : Type) [Fintype ι] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K)
  (Ξ₁ : IdealSheaf vk Ac.K) (ζ : Ac.Point) (x : Subalgebra vk.integer Ac.K),
  IsCube A₀ Ac ic μ (fun _ => 1) → Ac.IsStableIdeal Ξ₁ → IsGaussPoint Ac ζ → ζ.v (algebraMap k Ac.K Ac.F.ϖ) < 1 → IsCenterOnModel Ac.F Ξ₁ ζ x → IsSemistableAt Ac.boundaryIdeal x →
  ∃ C : FramedSemistableRing ζ, C.R = x ∧ (C.s = 0 ∧ radical C.R (Ac.boundaryIdeal C.R) = radical C.R {algebraMap k Ac.K C.ϖ * ∏ j, C.x' j}) ∧
    ∀ a, ∃ g, ∃ n : ι → ℤ, C.coord a = ic g * ∏ b, μ b ^ n b

def ExistsFiniteNetBoundedRatios : Prop := ∀ (ι : Type) [Fintype ι] (Q : Set (ι → ℝ)) (Z : Type u) (cen : (ι → ℝ) → Z)
  (E : Z → Finset (ι → ℤ)) (D : ℝ), IsCompact Q → (∀ r ∈ Q, ∀ b, 0 < r b) → 1 < D → (cen '' Q).Finite →
  ∃ T : Finset (ι → ℝ), (↑T ⊆ Q) ∧ ∀ r' ∈ Q, ∃ r ∈ T, cen r = cen r' ∧
    ∀ e ∈ E (cen r), D⁻¹ ≤ ∏ b, (r' b / r b) ^ e b ∧ ∏ b, (r' b / r b) ^ e b ≤ D

def ExistsCoordinateDeformationNotFixingAtRadius : Prop := ∀ (A : LocalizedFrame vk) (Ξ₁ J : IdealSheaf vk A.K) (ζ : A.Point) (C : FramedSemistableRing ζ) (m : ℝ),
  A.IsStableIdeal Ξ₁ → A.F.IsAdmissibleIdeal A.variety J → ζ ∈ A.F.tube A.variety → HasLogCoordinatesAtCenter A.F Ξ₁ ζ → IsCenterOnModel A.F Ξ₁ ζ C.R →
  (C.s = 0 ∧ radical C.R (A.boundaryIdeal C.R) = radical C.R {algebraMap k A.K C.ϖ * ∏ j, C.x' j}) → 0 < m → m < 1 → A.idealNorm J ζ < supNormOnBall A.F Ξ₁ J m ζ →
  ∃ l, ∀ α : PowerSeriesHom vk A.K Unit, C.IsCoordinateTranslation l α → ¬ IsInvariantUnderPolydisc ζ (fun _ => m) α

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsCellDecomposition
