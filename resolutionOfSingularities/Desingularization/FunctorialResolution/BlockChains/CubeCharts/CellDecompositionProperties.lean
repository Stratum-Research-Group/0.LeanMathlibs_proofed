import Desingularization.SemistableReduction.CubeCharts.CellDecompositionProperties
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.CubeDecompositionDefs
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.BallPresentations
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.CellDecompositionExists
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CellDecompositionExists.ExistsHomogeneousSncChart : Prop := ∀ (A₀ Ac : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (ι : Type) [Fintype ι] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K)
  (Ξ₁ : Desingularization.LogRegularModels.IdealSheaf k Ac.K) (ζ : Ac.Point) (x : Subalgebra k Ac.K),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A₀ Ac ic μ (fun _ => 1) → Ac.IsStable Ξ₁ → _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsGaussPoint Ac ζ → IsCenterOnNormalizedBlowup Ac.F Ξ₁ ζ x → Desingularization.LogRegularModels.IsRegularWithNormalCrossings Ac.uniformizerIdeal x →
  ∃ C : LogCoordinateSystem ζ, C.R = x ∧ Desingularization.LogRegularModels.radical C.R (Ac.uniformizerIdeal C.R) = Desingularization.LogRegularModels.radical C.R {∏ i, C.x i} ∧
    ∀ a, ∃ g, ∃ n : ι → ℤ, C.coord a = ic g * ∏ b, μ b ^ n b

def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CellDecompositionExists.ExistsCoordinateDeformationNotFixing : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (Ξ₁ J : Desingularization.LogRegularModels.IdealSheaf k A.K) (ζ : A.Point) (C : LogCoordinateSystem ζ) (m : ℝ),
  A.IsStable Ξ₁ → A.F.IsAdmissibleIdeal A.space J → ζ ∈ A.F.tube A.space → IsLogRegularAtCenterOnBlowup A.F Ξ₁ ζ → IsCenterOnNormalizedBlowup A.F Ξ₁ ζ C.R →
  Desingularization.LogRegularModels.radical C.R (A.uniformizerIdeal C.R) = Desingularization.LogRegularModels.radical C.R {∏ i, C.x i} → 0 < m → m < 1 → A.idealNorm J ζ < ballSup A.F Ξ₁ J m ζ →
  ∃ l, ∀ α : SeriesAlgHom k A.K Unit, C.IsCoordinateTranslation l α → ¬ IsInvariantUnderPolydisc ζ (fun _ => m) α

end Desingularization.SemistableReduction.CubeTranslations.CellDecompositionExists
