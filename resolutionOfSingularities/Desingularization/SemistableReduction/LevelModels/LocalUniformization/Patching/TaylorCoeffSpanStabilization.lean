import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.TaylorMapNorms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.TaylorCoeffsFinite
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LogTranslation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

namespace TaylorCoeffSpan
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K] {σ : Type}

theorem span_subset_of_subset_span {R : Subalgebra vk.integer K} {A B : Set K} (h : A ⊆ span R B) : span R A ⊆ span R B :=
  fun _ hx => (Submodule.span_le.mpr h) hx

theorem coeff_mem_span_taylorCoeffsOfDegreeLE {R : Subalgebra vk.integer K} (τ : K →ₐ[k] MvPowerSeries σ K) (hτ : ∀ a ∈ R, HasCoeffsIn (R : Set K) (τ a))
    (S : Set K) (m : ℕ) : ∀ f ∈ span R S, ∀ e : σ →₀ ℕ, e.degree ≤ m →
      coeff e (τ f) ∈ span R (taylorCoeffsOfDegreeLE (⇑τ) S m) := by
  intro f hf
  change f ∈ Submodule.span R S at hf
  induction hf using Submodule.span_induction with
  | mem x hx => intro e he; exact Submodule.subset_span ⟨x, hx, e, he, rfl⟩
  | zero => intro e _; rw [map_zero, map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    intro e he
    rw [map_add, map_add]
    exact Submodule.add_mem _ (hx e he) (hy e he)
  | smul a x _ hx =>
    intro e he
    classical
    have hax : a • x = (a : K) * x := by simp [Algebra.smul_def]
    rw [hax, map_mul, coeff_mul]
    refine Submodule.sum_mem _ fun p hp => ?_
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hdeg : p.2.degree ≤ m := by
      have hsum : p.1.degree + p.2.degree = e.degree := by rw [← map_add, hp']
      omega
    have h1 := Submodule.smul_mem _ (⟨coeff p.1 (τ a), hτ a a.2 p.1⟩ : R) (hx p.2 hdeg)
    simpa [Algebra.smul_def] using h1

def TaylorCoeffSpanStabilizesFrom {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j) (J : IdealSheaf vk K) (R : Subalgebra vk.integer K) (n : ℕ) : Prop :=
  ∃ (c : LogCoordinates R (pullback F.X F.π R)) (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K),
    (∀ f, constantCoeff (τ f) = f) ∧ IsLogTranslation c 1 τ ∧
    ∀ m, span R (taylorCoeffsOfDegreeLE (⇑τ) (pullback F.X J R) m) ⊆ span R (taylorCoeffsOfDegreeLE (⇑τ) (pullback F.X J R) n)

theorem taylorCoeffSpanStabilizesFrom_mono {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j} {J : IdealSheaf vk K} {R : Subalgebra vk.integer K} {n N : ℕ} (h : TaylorCoeffSpanStabilizesFrom F J R n)
    (hn : n ≤ N) : TaylorCoeffSpanStabilizesFrom F J R N := by
  obtain ⟨c, τ, h0, hT, hs⟩ := h
  exact ⟨c, τ, h0, hT, fun m => (hs m).trans (span_mono (taylorCoeffsOfDegreeLE_mono _ _ _ _ hn))⟩

variable [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem exists_taylorCoeffSpanStabilizesFrom_of_isLogChart (L : AlgebraicLemmas vk) (FC : FamilyLemmas vk) {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j) {J : IdealSheaf vk K} {A R₀ : Subalgebra vk.integer K}
    (hR₀ : IsPoint R₀) (C : LogCoordinates R₀ (pullback F.X F.π R₀)) {a₀ : k × (Fin C.r → ℤ)}
    (hLC : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart (pullback F.X F.π) A C.e C.monoid C.y C.W a₀) {S : Set K} (hSf : S.Finite) (hSA : S ⊆ A)
    (hS : ∀ R ∈ spec A, pullback F.X J R = span R S) : ∃ n, ∀ R ∈ spec A, TaylorCoeffSpanStabilizesFrom F J R n := by
  obtain ⟨τA, hτA, hkA'⟩ := (L.chartTaylor K (pullback F.X F.π) A C.r C.c C.d C.e C.monoid C.y C.W a₀ hLC).1 1
  have hkA : ∀ f ∈ A, HasCoeffsIn (A : Set K) (τA f) := hkA' A.one_mem
  have hlev : MapsFieldOfDefinitionToPowerSeries vk ⇑τA := Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.mapsFieldOfDefinitionToPowerSeries_of_isLogTranslation L FC hR₀ C τA hτA.1 hτA.2
  obtain ⟨D, hD⟩ := exists_forall_span_subset_span L.base (spanFG_iUnion_taylorCoeffsOfDegreeLE FC.coefFG FC.move_of_level_maps_to_finite_level (Or.inr hLC.1) τA hlev hkA hSf hSA)
    (taylorCoeffsOfDegreeLE_mono (⇑τA) S) (taylorCoeffsOfDegreeLE_subset (⇑τA) hkA hSA)
  refine ⟨D, fun R hR => ?_⟩
  have hAR : A ≤ R := ((L.base.spec_iff).mp hR).2.1
  obtain ⟨CR, τR, h0R, hTR, hkR, cc, hcc, hrel⟩ :=
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TruncatedSubstitution.exists_logCoordinates_isReparametrization_of_mem_spec L.chartGood L.taylorPt hLC τA hτA R hR
  obtain ⟨h, hu⟩ := hcc.2
  obtain ⟨c', hc', hinv⟩ := FC.hSeriesExtension.inv cc h.symm hcc.1 hu
  have hback : ∀ f, τR f = subst c' (τA f) := fun f => by rw [hrel, hinv]
  have hkAR : ∀ a ∈ R, HasCoeffsIn (R : Set K) (τA a) := fun a ha => by
    rw [hrel]; exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TruncatedSubstitution.coeffs_mem_subst FC.seriesExpansion_exists cc hcc.1 (τR a) (hkR a ha)
  have h1 : ∀ m, span R (taylorCoeffsOfDegreeLE (⇑τR) (pullback F.X J R) m) ⊆ span R (taylorCoeffsOfDegreeLE (⇑τA) S m) := by
    intro m
    refine span_subset_of_subset_span ?_
    rintro x ⟨f, hf, d', hd', rfl⟩
    rw [hback]
    refine span_subset_of_subset_span ?_ (coeff_subst_mem_span_coeff_of_degree_le FC.seriesExpansion_exists c' hc' (τA f) m d' hd')
    rintro z ⟨e', he', rfl⟩
    rw [hS R hR] at hf
    exact coeff_mem_span_taylorCoeffsOfDegreeLE τA hkAR S m f hf e' he'
  have h2 : ∀ m, span R (taylorCoeffsOfDegreeLE (⇑τA) S m) ⊆ span R (taylorCoeffsOfDegreeLE (⇑τR) (pullback F.X J R) m) := by
    intro m
    refine span_subset_of_subset_span ?_
    rintro x ⟨g, hg, d', hd', rfl⟩
    rw [hrel]
    refine span_mono ?_ (coeff_subst_mem_span_coeff_of_degree_le FC.seriesExpansion_exists cc hcc.1 (τR g) m d' hd')
    rintro z ⟨e', he', rfl⟩
    refine ⟨g, ?_, e', he', rfl⟩
    rw [hS R hR]; exact Submodule.subset_span hg
  refine ⟨CR, τR, h0R, hTR, fun m => ?_⟩
  refine (h1 m).trans (span_subset_of_subset_span ?_ |>.trans (h2 D))
  intro x hx
  have hxD := hD m (Submodule.subset_span hx)
  exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.NormalizedBlowupCharts.span_subset_span_of_le hAR _ hxD

end TaylorCoeffSpan
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
