import Desingularization.SemistableReduction.Patching.TaylorDerivNormBallSup
import Desingularization.FunctorialResolution.BlockChains.Patching.TaylorCoeffsDegreeLE
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

namespace TaylorCoeffSpan
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorCoeffSpan.coeff_mem_spanIn_of_isTaylor (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) {j : ℕ} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) {J : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K}
    (hpt : IsPoint R) (hπ : Desingularization.LogRegularModels.pullback F.X F.π R ⊆ R) (c : Desingularization.LogRegularModels.LogCoordinates R (Desingularization.LogRegularModels.pullback F.X F.π R))
    (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (hT : IsLogTranslation c 1 τ) (c' : Desingularization.LogRegularModels.LogCoordinates R (Desingularization.LogRegularModels.pullback F.X F.π R))
    (τ' : K →ₐ[k] MvPowerSeries (Fin c'.r ⊕ Fin c'.c ⊕ Fin c'.d) K) (h0' : ∀ f, constantCoeff (τ' f) = f)
    (hT' : IsLogTranslation c' 1 τ') (f : K) (hf : f ∈ Desingularization.LogRegularModels.pullback F.X J R) (d : (Fin c'.r ⊕ Fin c'.c ⊕ Fin c'.d) →₀ ℕ) :
    coeff d (τ' f) ∈ Desingularization.LogRegularModels.spanIn R (taylorCoeffsDegreeLE (⇑τ) (Desingularization.LogRegularModels.pullback F.X J R) d.degree) := by
  obtain ⟨cc, hcc, hfac⟩ := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorCoordinateChange.exists_subst_eq_of_isLogTranslation L.taylorPt L.monomialsMemMono L.monoUnit (Desingularization.LogRegularModels.pullback F.X F.π) R hpt hπ c' c
    τ' τ h0' hT' h0 hT
  rw [hfac]
  refine spanIn_mono ?_ (coeff_subst_mem_spanIn FC.seriesExpansion_exists cc hcc (τ f) d.degree d le_rfl)
  rintro x ⟨e, he, rfl⟩
  exact ⟨f, hf, e, he, rfl⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorCoeffSpan.taylorMapComputesDerivNormAndBallSup_of_familyResults (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) : TaylorMapComputesDerivNormAndBallSup k := by
  intro K _ _ j F s J hs hJ w hw R hR c τ h0 hT
  obtain ⟨huniq, hpt, hπ, hJR⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorCoeffSpan.isModelCenter_unique_isPoint_pullback_subset L F hs hJ hw hR
  have hN : IsNoetherianRing R := (L.base.pt hpt).2.2.2.1
  have hc : w.HasCenter R := hR.2
  have hk := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogOrder.hasCoeffsIn_taylor_of_isLogTranslation L.taylorPt hpt c τ h0 hT
  have hER : ∀ n, taylorCoeffsDegreeLE (⇑τ) (Desingularization.LogRegularModels.pullback F.X J R) n ⊆ R := taylorCoeffsDegreeLE_subset (⇑τ) hk hJR
  have h0E : ∀ n, (0 : K) ∈ taylorCoeffsDegreeLE (⇑τ) (Desingularization.LogRegularModels.pullback F.X J R) n := fun n => zero_mem_taylorCoeffsDegreeLE τ _ n
  have hoth : ∀ R', IsCenterOnNormalizedBlowup F s w R' → ∀ (c' : Desingularization.LogRegularModels.LogCoordinates R' (Desingularization.LogRegularModels.pullback F.X F.π R'))
      (τ' : K →ₐ[k] MvPowerSeries (Fin c'.r ⊕ Fin c'.c ⊕ Fin c'.d) K), (∀ f, constantCoeff (τ' f) = f) →
      IsLogTranslation c' 1 τ' → ∀ f ∈ Desingularization.LogRegularModels.pullback F.X J R', ∀ d : (Fin c'.r ⊕ Fin c'.c ⊕ Fin c'.d) →₀ ℕ,
      coeff d (τ' f) ∈ Desingularization.LogRegularModels.spanIn R (taylorCoeffsDegreeLE (⇑τ) (Desingularization.LogRegularModels.pullback F.X J R) d.degree) := by
    intro R' hR' c' τ' h0' hT' f hf d
    obtain rfl := huniq R' hR'
    exact _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorCoeffSpan.coeff_mem_spanIn_of_isTaylor L FC F hpt hπ c τ h0 hT c' τ' h0' hT' f hf d
  refine ⟨fun n => ?_, fun r hr0 hr1 => ?_⟩
  · obtain ⟨x, hxE, hmax⟩ := Desingularization.SemistableReduction.Cubes.TaylorCoeffSpan.exists_mem_forall_le_of_mem_spanIn L.base hN w hc (hER n) (h0E n)
    have hG : IsGreatest {t | ∃ R, IsCenterOnNormalizedBlowup F s w R ∧ HasLogTaylorExpansion (Desingularization.LogRegularModels.pullback F.X F.π) R fun _ τ =>
        ∃ f ∈ Desingularization.LogRegularModels.pullback F.X J R, ∃ d, Finsupp.degree d ≤ n ∧ t = w.v (coeff d (τ f))} (w.v x) := by
      refine ⟨?_, ?_⟩
      · obtain ⟨f, hf, d, hd, rfl⟩ := hxE
        exact ⟨R, hR, c, τ, h0, hT, f, hf, d, hd, rfl⟩
      · rintro t ⟨R', hR', c', τ', h0', hT', f, hf, d, hd, rfl⟩
        exact hmax _ (spanIn_mono (taylorCoeffsDegreeLE_mono _ _ _ _ hd) (hoth R' hR' c' τ' h0' hT' f hf d))
    have hD : maxDerivNorm F s J n w = w.v x := hG.csSup_eq
    rw [hD]
    refine ⟨fun f hf d hd => hmax _ (Submodule.subset_span ⟨f, hf, d, hd, rfl⟩), ?_⟩
    obtain ⟨f, hf, d, hd, rfl⟩ := hxE
    exact ⟨f, hf, d, hd, rfl⟩
  · obtain ⟨m, x, hxE, hmax⟩ := Desingularization.SemistableReduction.Cubes.TaylorCoeffSpan.exists_mem_forall_mul_pow_le_of_mem_spanIn L.base hN w hc (taylorCoeffsDegreeLE_mono _ _) hER h0E hr0 hr1
    obtain ⟨f0, hf0, d0, hd0, rfl⟩ := hxE
    have hval : w.v (coeff d0 (τ f0)) * r ^ d0.degree = w.v (coeff d0 (τ f0)) * r ^ m := by
      apply le_antisymm
      · exact hmax _ _ (Submodule.subset_span ⟨f0, hf0, d0, le_rfl, rfl⟩)
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1 hd0) (w.nonneg _)
    have hG : IsGreatest {t | ∃ R, IsCenterOnNormalizedBlowup F s w R ∧ HasLogTaylorExpansion (Desingularization.LogRegularModels.pullback F.X F.π) R fun _ τ =>
        ∃ f ∈ Desingularization.LogRegularModels.pullback F.X J R, ∃ d, t = w.v (coeff d (τ f)) * r ^ Finsupp.degree d}
        (w.v (coeff d0 (τ f0)) * r ^ d0.degree) := by
      refine ⟨⟨R, hR, c, τ, h0, hT, f0, hf0, d0, rfl⟩, ?_⟩
      rintro t ⟨R', hR', c', τ', h0', hT', f, hf, d, rfl⟩
      rw [hval]
      exact hmax _ _ (hoth R' hR' c' τ' h0' hT' f hf d)
    have hD : ballSup F s J r w = w.v (coeff d0 (τ f0)) * r ^ d0.degree := hG.csSup_eq
    rw [hD]
    refine ⟨fun f hf d => ?_, f0, hf0, d0, rfl⟩
    rw [hval]
    exact hmax _ _ (Submodule.subset_span ⟨f, hf, d, le_rfl, rfl⟩)

end TaylorCoeffSpan

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.taylorMapComputesDerivNormAndBallSup_of_localAlgebraInputs (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) : TaylorMapComputesDerivNormAndBallSup k := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorCoeffSpan.taylorMapComputesDerivNormAndBallSup_of_familyResults L FC

end Desingularization.SemistableReduction.Cubes
