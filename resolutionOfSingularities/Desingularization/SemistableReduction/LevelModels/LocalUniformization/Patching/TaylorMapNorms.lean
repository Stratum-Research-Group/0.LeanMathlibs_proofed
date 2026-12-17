import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.TaylorCoeffs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.TaylorCoeffsFinite
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.IntegralClosureIdealFinite
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LogTranslation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

namespace TaylorCoeffSpan
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

theorem coeff_isLogTranslation_mem_span_taylorCoeffsOfDegreeLE (L : AlgebraicLemmas vk) (FC : FamilyLemmas vk) {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j) {J : IdealSheaf vk K} {R : Subalgebra vk.integer K}
    (hpt : IsPoint R) (hπ : pullback F.X F.π R ⊆ R) (c : LogCoordinates R (pullback F.X F.π R))
    (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (hT : IsLogTranslation c 1 τ) (c' : LogCoordinates R (pullback F.X F.π R))
    (τ' : K →ₐ[k] MvPowerSeries (Fin c'.r ⊕ Fin c'.c ⊕ Fin c'.d) K) (h0' : ∀ f, constantCoeff (τ' f) = f)
    (hT' : IsLogTranslation c' 1 τ') (f : K) (hf : f ∈ pullback F.X J R) (d : (Fin c'.r ⊕ Fin c'.c ⊕ Fin c'.d) →₀ ℕ) :
    coeff d (τ' f) ∈ span R (taylorCoeffsOfDegreeLE (⇑τ) (pullback F.X J R) d.degree) := by
  obtain ⟨cc, hcc, hfac⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TaylorCoordinateChanges.exists_subst_eq_of_isLogTranslation L.taylorPt L.monomialsMemMono L.monoUnit (pullback F.X F.π) R hpt hπ c' c
    τ' τ h0' hT' h0 hT
  rw [hfac]
  refine span_mono ?_ (coeff_subst_mem_span_coeff_of_degree_le FC.seriesExpansion_exists cc hcc (τ f) d.degree d le_rfl)
  rintro x ⟨e, he, rfl⟩
  exact ⟨f, hf, e, he, rfl⟩

theorem taylorMapComputesNorms (L : AlgebraicLemmas vk) (FC : FamilyLemmas vk) : TaylorMapComputesNorms vk := by
  intro K _ _ j F s J hs hJ w hw R hR c τ h0 hT
  obtain ⟨huniq, hpt, hπ, hJR⟩ := isCenterOnModel_unique_isPoint_pullback_subset L F hs hJ hw hR
  have hc : w.HasCenter R := hR.2
  have hk := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TruncatedSubstitution.coeffs_mem_of_isLogTranslation L.taylorPt hpt c τ h0 hT
  have hER : ∀ n, taylorCoeffsOfDegreeLE (⇑τ) (pullback F.X J R) n ⊆ R := taylorCoeffsOfDegreeLE_subset (⇑τ) hk hJR
  have h0E : ∀ n, (0 : K) ∈ taylorCoeffsOfDegreeLE (⇑τ) (pullback F.X J R) n := fun n => zero_mem_taylorCoeffsOfDegreeLE τ _ n
  obtain ⟨T0, hT0f, hT0⟩ : ∃ T0 : Set K, T0.Finite ∧ pullback F.X J R = span R T0 := by
    obtain ⟨R0, hR0, d0⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.NormalizedBlowupCharts.exists_dominates_of_mem_normalizedBlowup hR.1
    obtain ⟨-, -, T, hTf, -, hT⟩ := L.idls.at_pt (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties.isOpenSubspace_self_of_isSeparatedVariety F.var) hJ.1 hR0
    refine ⟨T, hTf, ?_⟩
    rw [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.NormalizedBlowupCharts.pullback_eq_span_of_dominates L.base F.var hR0 (L.base.pt hpt).1 d0 J, hT]
    apply Set.Subset.antisymm
    · exact SetLike.coe_subset_coe.2 (Submodule.span_le.2 (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.IntegralClosureIdealFiniteness.span_subset_span_of_le d0.1 T))
    · exact Submodule.span_mono Submodule.subset_span
  have hT0R : T0 ⊆ R := fun t ht => hJR (hT0 ▸ Submodule.subset_span ht)
  have hlev : MapsFieldOfDefinitionToPowerSeries vk ⇑τ := Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.mapsFieldOfDefinitionToPowerSeries_of_isLogTranslation L FC hpt c τ h0 hT
  have hFn : ∀ n, SpanFG R (taylorCoeffsOfDegreeLE (⇑τ) (pullback F.X J R) n) := fun n => by rw [hT0]; exact spanFG_taylorCoeffsOfDegreeLE_span τ hk hT0f n
  have hFu : SpanFG R (⋃ n, taylorCoeffsOfDegreeLE (⇑τ) (pullback F.X J R) n) := by
    rw [hT0]; exact spanFG_iUnion_taylorCoeffsOfDegreeLE_span FC.coefFG FC.move_of_level_maps_to_finite_level (Or.inl hpt) τ hlev hk hT0f hT0R
  have hoth : ∀ R', IsCenterOnModel F s w R' → ∀ (c' : LogCoordinates R' (pullback F.X F.π R'))
      (τ' : K →ₐ[k] MvPowerSeries (Fin c'.r ⊕ Fin c'.c ⊕ Fin c'.d) K), (∀ f, constantCoeff (τ' f) = f) →
      IsLogTranslation c' 1 τ' → ∀ f ∈ pullback F.X J R', ∀ d : (Fin c'.r ⊕ Fin c'.c ⊕ Fin c'.d) →₀ ℕ,
      coeff d (τ' f) ∈ span R (taylorCoeffsOfDegreeLE (⇑τ) (pullback F.X J R) d.degree) := by
    intro R' hR' c' τ' h0' hT' f hf d
    obtain rfl := huniq R' hR'
    exact coeff_isLogTranslation_mem_span_taylorCoeffsOfDegreeLE L FC F hpt hπ c τ h0 hT c' τ' h0' hT' f hf d
  refine ⟨fun n => ?_, fun r hr0 hr1 => ?_⟩
  · obtain ⟨x, hxE, hmax⟩ := Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.TaylorCoeffSpan.exists_mem_forall_mem_span_toFun_le L.base w hc (hFn n) (hER n) (h0E n)
    have hG : IsGreatest {t | ∃ R, IsCenterOnModel F s w R ∧ HasLogTaylorExpansion (pullback F.X F.π) R fun _ τ =>
        ∃ f ∈ pullback F.X J R, ∃ d, Finsupp.degree d ≤ n ∧ t = w.v (coeff d (τ f))} (w.v x) := by
      refine ⟨?_, ?_⟩
      · obtain ⟨f, hf, d, hd, rfl⟩ := hxE
        exact ⟨R, hR, c, τ, h0, hT, f, hf, d, hd, rfl⟩
      · rintro t ⟨R', hR', c', τ', h0', hT', f, hf, d, hd, rfl⟩
        exact hmax _ (span_mono (taylorCoeffsOfDegreeLE_mono _ _ _ _ hd) (hoth R' hR' c' τ' h0' hT' f hf d))
    have hD : maxTaylorCoeffNorm F s J n w = w.v x := hG.csSup_eq
    rw [hD]
    refine ⟨fun f hf d hd => hmax _ (Submodule.subset_span ⟨f, hf, d, hd, rfl⟩), ?_⟩
    obtain ⟨f, hf, d, hd, rfl⟩ := hxE
    exact ⟨f, hf, d, hd, rfl⟩
  · obtain ⟨m, x, hxE, hmax⟩ := Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.TaylorCoeffSpan.exists_mem_forall_mem_span_toFun_mul_pow_le L.base w hc hFu hFn (taylorCoeffsOfDegreeLE_mono _ _) hER h0E hr0 hr1
    obtain ⟨f0, hf0, d0, hd0, rfl⟩ := hxE
    have hval : w.v (coeff d0 (τ f0)) * r ^ d0.degree = w.v (coeff d0 (τ f0)) * r ^ m := by
      apply le_antisymm
      · exact hmax _ _ (Submodule.subset_span ⟨f0, hf0, d0, le_rfl, rfl⟩)
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1 hd0) (w.nonneg _)
    have hG : IsGreatest {t | ∃ R, IsCenterOnModel F s w R ∧ HasLogTaylorExpansion (pullback F.X F.π) R fun _ τ =>
        ∃ f ∈ pullback F.X J R, ∃ d, t = w.v (coeff d (τ f)) * r ^ Finsupp.degree d}
        (w.v (coeff d0 (τ f0)) * r ^ d0.degree) := by
      refine ⟨⟨R, hR, c, τ, h0, hT, f0, hf0, d0, rfl⟩, ?_⟩
      rintro t ⟨R', hR', c', τ', h0', hT', f, hf, d, rfl⟩
      rw [hval]
      exact hmax _ _ (hoth R' hR' c' τ' h0' hT' f hf d)
    have hD : supNormOnBall F s J r w = w.v (coeff d0 (τ f0)) * r ^ d0.degree := hG.csSup_eq
    rw [hD]
    refine ⟨fun f hf d => ?_, f0, hf0, d0, rfl⟩
    rw [hval]
    exact hmax _ _ (Submodule.subset_span ⟨f, hf, d, le_rfl, rfl⟩)

end TaylorCoeffSpan

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem taylorMapComputesNorms_of_familyLemmas (L : AlgebraicLemmas vk) (FC : FamilyLemmas vk) : TaylorMapComputesNorms vk := TaylorCoeffSpan.taylorMapComputesNorms L FC

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
