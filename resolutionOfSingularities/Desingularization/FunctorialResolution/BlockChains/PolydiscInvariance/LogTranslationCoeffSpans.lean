import Desingularization.SemistableReduction.PolydiscInvariance.LogTranslationCoeffSpans
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.IdealNormGenerator
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.CubeTranslations.ConstantNormIffBallInUnitBall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {K : Type u} [Field K] [Algebra k K] {σ : Type}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.preservesCoeffs_of_isLogTranslation (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hR : IsPoint R) (c : Desingularization.LogRegularModels.LogCoordinates R (π R))
    (τ : SeriesAlgHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (hτ : IsDeformation τ) (ht : IsLogTranslation c 1 τ) : PreservesCoeffs τ (R : Set K) := by
  obtain ⟨τ₀, h₀, ht₀, hk₀⟩ := (hL.taylorPt K π R hR c).1 1
  have : τ = τ₀ := (hL.taylorPt K π R hR c).2 τ τ₀ hτ h₀ (fun i => by rw [ht.1 i, ht₀.1 i])
    (fun i => by rw [ht.2.1 i, ht₀.2.1 i]) (fun i => by rw [ht.2.2 i, ht₀.2.2 i])
  subst this
  exact hk₀ (one_mem R)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.hasCoeffsIn_spanIn_apply_generator_of_isLogTranslation (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hSA : CoeffSpanProperties k) {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hR : IsPoint R) (hπR : π R ⊆ R)
    (c : Desingularization.LogRegularModels.LogCoordinates R (π R)) (τ : SeriesAlgHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (hτ : IsDeformation τ) (ht : IsLogTranslation c 1 τ)
    {p : K} (hp : π R = Desingularization.LogRegularModels.spanIn R {p}) (hp0 : p ≠ 0) : HasCoeffsIn (Desingularization.LogRegularModels.spanIn R {p}) (τ p) := by
  obtain ⟨a₀, ha₀, -, hrad⟩ := c.bdry
  have hgR : LogCharts.laurentMonomial c.e a₀ ∈ R := (hL.monomialsMemMono K π R hR hπR c a₀ ha₀).1.1
  have hsc : MapsToUnitMultiple (R : Set K) τ (LogCharts.laurentMonomial c.e a₀) :=
    mapsToUnitMultiple_laurentMonomial hSA c.e (fun i => mapsToUnitMultiple_of_eq_mul_one_add_X (Sum.inl i) (ht.1 i)) a₀
  have hgrad : LogCharts.laurentMonomial c.e a₀ ∈ Desingularization.LogRegularModels.radical R {p} := by
    have h1 : LogCharts.laurentMonomial c.e a₀ ∈ Desingularization.LogRegularModels.radical R (π R) := by
      rw [hrad]; exact self_mem_radical_singleton hgR
    obtain ⟨_, n, hn⟩ := h1
    have hsp : Desingularization.LogRegularModels.spanIn R (π R) = Desingularization.LogRegularModels.spanIn R {p} := by rw [hp, spanIn_spanIn]
    exact ⟨hgR, n, by rw [← hsp]; exact hn⟩
  have hpR : p ∈ R := hπR (by rw [hp]; exact subset_spanIn _ _ rfl)
  exact hL.monoUnit K R hR τ (LogCharts.laurentMonomial c.e a₀) p hτ (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.preservesCoeffs_of_isLogTranslation hL hR c τ hτ ht) hgR (Units.ne_zero _)
    (hasCoeffsIn_spanIn_of_mapsToUnitMultiple hsc) hpR hp0 hgrad

end Desingularization.SemistableReduction.CubeTranslations.ConstantNormIffBallInUnitBall
