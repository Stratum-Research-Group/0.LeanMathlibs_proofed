import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.ThickStableCharts
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
def ExistsUniversalAmbientFieldLargeResidue : Prop := Desingularization.LogResolution.StableCharts.ExistsStableTranslationChartOverAllGrounds.{u} → ∀ c : Cardinal.{u}, ∃ (Ω : Type u) (_ : NormedField Ω) (_ : IsUltrametricDist Ω)
  (_ : CompleteSpace Ω) (_ : IsAlgClosed Ω) (_ : Algebra k Ω) (c' : Cardinal.{u}), c < c' ∧
  (∀ (K : Type u) [Field K] [Algebra k K], Cardinal.mk K < c' → ∀ v : Valuation K ℝ≥0,
    (∀ x : k, x ≠ 0 → v (algebraMap k K x) = 1) → ∃ P : K →ₐ[k] Ω, ∀ f, ‖P f‖₊ = v f) ∧
  IsLargeHahnFieldOfCard (PrimeField Ω) Ω c' ∧ IsLargeHahnField (PrimeField Ω) Ω ∧ c' ≤ Cardinal.mk (IsLocalRing.ResidueField (normValuation Ω).valuationSubring) ∧
  Desingularization.LogResolution.StableCharts.ExistsStableTranslationChart (PrimeField Ω) Ω
def ExistsImageCoordinateTranslationWithAffineCenter : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω] (η : SeminormPoint k K) (P : K →ₐ[k] Ω) (L : IntermediateField (PrimeField Ω) Ω) (σ : LogRegularLocalRing η) (l : σ.CoordinateIndex)
  (α : PowerSeriesHom k K Unit) (cap : ℝ), IsIsometricEmbedding η P → IsImageOf P L → σ.IsCoordinateTranslation l α → 0 < cap → cap < 1 →
  ∃ Ax : Desingularization.LogResolution.StableCharts.CoordinateTranslation L, (∃ B, IsAffineModel (groundField k Ω) (normValuation Ω) L B ∧ (Ax.σ.R : Set Ω) = centerLocalization (normValuation Ω) B) ∧ Ax.cap = cap ∧
    IsImageDirection P α Ax.τ ∧ ∀ t, 0 < t → (Ax.IsNormNonincreasingOnDisc t ↔ IsInvariantUnderPolydisc η (fun _ => t) α)
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer
