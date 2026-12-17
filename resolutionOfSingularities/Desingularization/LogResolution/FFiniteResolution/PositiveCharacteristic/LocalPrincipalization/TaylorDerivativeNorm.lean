import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.TaylorCoefficients
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

namespace TaylorCoeffSpans
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {K : Type u} [Field K] [Algebra k K]

theorem coeff_mem_spanIn_of_isLogTaylorTranslation (L : CommutativeAlgebraHypotheses k) (FC : FamilyHypotheses k) {j : ℕ} (F : TorusVarietyWithBoundary k K j) {J : IdealSheaf k K} {R : Subalgebra k K}
    (hpt : IsPoint R) (hπ : pullback F.X F.π R ⊆ R) (c : LogCoordinates R (pullback F.X F.π R))
    (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (hT : IsLogTaylorTranslation c 1 τ) (c' : LogCoordinates R (pullback F.X F.π R))
    (τ' : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c'.r ⊕ Fin c'.c ⊕ Fin c'.d) K) (h0' : ∀ f, constantCoeff (τ' f) = f)
    (hT' : IsLogTaylorTranslation c' 1 τ') (f : K) (hf : f ∈ pullback F.X J R) (d : (Fin c'.r ⊕ Fin c'.c ⊕ Fin c'.d) →₀ ℕ) :
    coeff d (τ' f) ∈ spanIn R (taylorCoeffsUpToDegree (⇑τ) (pullback F.X J R) d.degree) := by
  obtain ⟨cc, hcc, hfac⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.TaylorCoordinateChange.exists_taylor_eq_subst L.taylorPt L.monomialsMemMono L.monoUnit (pullback F.X F.π) R hpt hπ c' c
    τ' τ h0' hT' h0 hT
  rw [hfac]
  refine spanIn_mono ?_ (coeff_subst_mem_spanIn_coeff_degree_le FC.seriesExpansion_exists cc hcc (τ f) d.degree d le_rfl)
  rintro x ⟨e, he, rfl⟩
  exact ⟨f, hf, e, he, rfl⟩

theorem derivNormAndBallSupViaTaylor_of_familyHypotheses (L : CommutativeAlgebraHypotheses k) (FC : FamilyHypotheses k) : DerivNormAndBallSupViaTaylor k := by
  intro K _ _ j F s J hs hJ w hw R hR c τ h0 hT
  obtain ⟨huniq, hpt, hπ, hJR⟩ := isCenterOnModel_unique_isPoint_pullback_subset L F hs hJ hw hR
  have hN : IsNoetherianRing R := (L.base.pt hpt).2.2.2.1
  have hc : w.HasCenterOn R := hR.2
  have hk := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogOrder.coefIn_of_isLogTaylorTranslation L.taylorPt hpt c τ h0 hT
  have hER : ∀ n, taylorCoeffsUpToDegree (⇑τ) (pullback F.X J R) n ⊆ R := taylorCoeffsUpToDegree_subset (⇑τ) hk hJR
  have h0E : ∀ n, (0 : K) ∈ taylorCoeffsUpToDegree (⇑τ) (pullback F.X J R) n := fun n => zero_mem_taylorCoeffsUpToDegree τ _ n
  have hoth : ∀ R', IsCenterOnBlowup F s w R' → ∀ (c' : LogCoordinates R' (pullback F.X F.π R'))
      (τ' : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c'.r ⊕ Fin c'.c ⊕ Fin c'.d) K), (∀ f, constantCoeff (τ' f) = f) →
      IsLogTaylorTranslation c' 1 τ' → ∀ f ∈ pullback F.X J R', ∀ d : (Fin c'.r ⊕ Fin c'.c ⊕ Fin c'.d) →₀ ℕ,
      coeff d (τ' f) ∈ spanIn R (taylorCoeffsUpToDegree (⇑τ) (pullback F.X J R) d.degree) := by
    intro R' hR' c' τ' h0' hT' f hf d
    obtain rfl := huniq R' hR'
    exact coeff_mem_spanIn_of_isLogTaylorTranslation L FC F hpt hπ c τ h0 hT c' τ' h0' hT' f hf d
  refine ⟨fun n => ?_, fun r hr0 hr1 => ?_⟩
  · obtain ⟨x, hxE, hmax⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TaylorCoeffSpans.exists_mem_forall_mem_spanIn_toFun_le L.base hN w hc (hER n) (h0E n)
    have hG : IsGreatest {t | ∃ R, IsCenterOnBlowup F s w R ∧ HasTaylorFamily (pullback F.X F.π) R fun _ τ =>
        ∃ f ∈ pullback F.X J R, ∃ d, Finsupp.degree d ≤ n ∧ t = w.v (coeff d (τ f))} (w.v x) := by
      refine ⟨?_, ?_⟩
      · obtain ⟨f, hf, d, hd, rfl⟩ := hxE
        exact ⟨R, hR, c, τ, h0, hT, f, hf, d, hd, rfl⟩
      · rintro t ⟨R', hR', c', τ', h0', hT', f, hf, d, hd, rfl⟩
        exact hmax _ (spanIn_mono (taylorCoeffsUpToDegree_mono _ _ _ _ hd) (hoth R' hR' c' τ' h0' hT' f hf d))
    have hD : maxDerivNorm F s J n w = w.v x := hG.csSup_eq
    rw [hD]
    refine ⟨fun f hf d hd => hmax _ (Submodule.subset_span ⟨f, hf, d, hd, rfl⟩), ?_⟩
    obtain ⟨f, hf, d, hd, rfl⟩ := hxE
    exact ⟨f, hf, d, hd, rfl⟩
  · obtain ⟨m, x, hxE, hmax⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TaylorCoeffSpans.exists_mem_forall_mem_spanIn_toFun_mul_pow_le L.base hN w hc (taylorCoeffsUpToDegree_mono _ _) hER h0E hr0 hr1
    obtain ⟨f0, hf0, d0, hd0, rfl⟩ := hxE
    have hval : w.v (coeff d0 (τ f0)) * r ^ d0.degree = w.v (coeff d0 (τ f0)) * r ^ m := by
      apply le_antisymm
      · exact hmax _ _ (Submodule.subset_span ⟨f0, hf0, d0, le_rfl, rfl⟩)
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1 hd0) (w.nonneg _)
    have hG : IsGreatest {t | ∃ R, IsCenterOnBlowup F s w R ∧ HasTaylorFamily (pullback F.X F.π) R fun _ τ =>
        ∃ f ∈ pullback F.X J R, ∃ d, t = w.v (coeff d (τ f)) * r ^ Finsupp.degree d}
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

end TaylorCoeffSpans

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem derivNormAndBallSupViaTaylor_of_familyHypotheses (L : CommutativeAlgebraHypotheses k) (FC : FamilyHypotheses k) : DerivNormAndBallSupViaTaylor k := Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TaylorCoeffSpans.derivNormAndBallSupViaTaylor_of_familyHypotheses L FC

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
