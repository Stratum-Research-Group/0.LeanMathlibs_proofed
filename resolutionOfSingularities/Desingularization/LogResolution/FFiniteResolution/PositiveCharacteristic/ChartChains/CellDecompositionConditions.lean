import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.LocalHypothesesAndConclusions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallTranslation
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.OrderCalculus
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogBlowupTaylorProperties
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCellDecomposition
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def ExistsHomogeneousSncChart : Prop := ∀ (A₀ Ac : LocalizedFrame k) (ι : Type) [Fintype ι] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K)
  (Ξ₁ : IdealSheaf k Ac.K) (ζ : Ac.Point) (x : Subalgebra k Ac.K),
  IsCube A₀ Ac ic μ (fun _ => 1) → Ac.IsStable Ξ₁ → IsGaussPoint Ac ζ → IsCenterOnBlowup Ac.F Ξ₁ ζ x → IsSimpleNormalCrossingsAt Ac.boundaryIdeal x →
  ∃ C : LogRegularLocalRing ζ, C.R = x ∧ radicalIn C.R (Ac.boundaryIdeal C.R) = radicalIn C.R {∏ i, C.x i} ∧
    ∀ a, ∃ g, ∃ n : ι → ℤ, C.coord a = ic g * ∏ b, μ b ^ n b

def FiniteNetBoundedRatios : Prop := ∀ (ι : Type) [Fintype ι] (Q : Set (ι → ℝ)) (Z : Type u) (cen : (ι → ℝ) → Z)
  (E : Z → Finset (ι → ℤ)) (D : ℝ), IsCompact Q → (∀ r ∈ Q, ∀ b, 0 < r b) → 1 < D → (cen '' Q).Finite →
  ∃ T : Finset (ι → ℝ), (↑T ⊆ Q) ∧ ∀ r' ∈ Q, ∃ r ∈ T, cen r = cen r' ∧
    ∀ e ∈ E (cen r), D⁻¹ ≤ ∏ b, (r' b / r b) ^ e b ∧ ∏ b, (r' b / r b) ^ e b ≤ D

def ExistsCoordinateNotFixingAtRadius : Prop := ∀ (A : LocalizedFrame k) (Ξ₁ J : IdealSheaf k A.K) (ζ : A.Point) (C : LogRegularLocalRing ζ) (m : ℝ),
  A.IsStable Ξ₁ → A.F.IsAdmissibleIdeal A.space J → ζ ∈ A.F.tube A.space → IsLogRegularAtCenter A.F Ξ₁ ζ → IsCenterOnBlowup A.F Ξ₁ ζ C.R →
  radicalIn C.R (A.boundaryIdeal C.R) = radicalIn C.R {∏ i, C.x i} → 0 < m → m < 1 → A.idealNorm J ζ < ballSup A.F Ξ₁ J m ζ →
  ∃ l, ∀ α : PowerSeriesHom k A.K Unit, C.IsCoordinateTranslation l α → ¬ IsInvariantUnderPolydisc ζ (fun _ => m) α

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCellDecomposition
