import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.TaylorCoeffs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.FiniteLevelDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.TaylorCoeffSpan
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

theorem taylorCoeffsOfDegreeLE_span_subset_span {R : Subalgebra vk.integer K} (τ : K →ₐ[k] MvPowerSeries σ K) (hk : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f)) (T : Set K) (n : ℕ) :
    taylorCoeffsOfDegreeLE (⇑τ) (span R T) n ⊆ span R (taylorCoeffsOfDegreeLE (⇑τ) T n) := by
  classical
  rintro x ⟨f, hf, d, hd, rfl⟩
  change f ∈ Submodule.span R T at hf
  induction hf using Submodule.span_induction generalizing d with
  | mem t ht => exact Submodule.subset_span ⟨t, ht, d, hd, rfl⟩
  | zero => rw [map_zero, map_zero]; exact Submodule.zero_mem _
  | add a b _ _ iha ihb => rw [map_add, map_add]; exact Submodule.add_mem _ (iha d hd) (ihb d hd)
  | smul r a _ ih =>
    have e : r • a = (r : K) * a := by simp [Algebra.smul_def]
    rw [e, map_mul, coeff_mul]
    refine Submodule.sum_mem _ fun p hp => ?_
    have hp' : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    have hdeg : p.2.degree ≤ n := by
      have : d.degree = p.1.degree + p.2.degree := by rw [← hp', map_add]
      omega
    exact Submodule.smul_mem _ (⟨_, hk r r.2 p.1⟩ : R) (ih p.2 hdeg)

theorem span_taylorCoeffsOfDegreeLE_span {R : Subalgebra vk.integer K} (τ : K →ₐ[k] MvPowerSeries σ K) (hk : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f)) (T : Set K) (n : ℕ) :
    span R (taylorCoeffsOfDegreeLE (⇑τ) T n) = span R (taylorCoeffsOfDegreeLE (⇑τ) (span R T) n) := by
  apply Set.Subset.antisymm
  · refine span_mono ?_
    rintro x ⟨f, hf, d, hd, rfl⟩
    exact ⟨f, Submodule.subset_span hf, d, hd, rfl⟩
  · exact SetLike.coe_subset_coe.2 (Submodule.span_le.2 (taylorCoeffsOfDegreeLE_span_subset_span τ hk T n))

theorem taylorCoeffsOfDegreeLE_finite [Finite σ] (τ : K → MvPowerSeries σ K) {T : Set K} (hT : T.Finite) (n : ℕ) : (taylorCoeffsOfDegreeLE τ T n).Finite := by
  refine ((hT.prod (Finsupp.finite_of_degree_le (σ := σ) n)).image fun p => coeff p.2 (τ p.1)).subset ?_
  rintro x ⟨f, hf, d, hd, rfl⟩
  exact ⟨(f, d), ⟨hf, hd⟩, rfl⟩

theorem spanFG_taylorCoeffsOfDegreeLE_span [Finite σ] {R : Subalgebra vk.integer K} (τ : K →ₐ[k] MvPowerSeries σ K) (hk : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f))
    {T : Set K} (hT : T.Finite) (n : ℕ) : SpanFG R (taylorCoeffsOfDegreeLE (⇑τ) (span R T) n) :=
  ⟨taylorCoeffsOfDegreeLE (⇑τ) T n, taylorCoeffsOfDegreeLE_finite _ hT n, span_taylorCoeffsOfDegreeLE_span τ hk T n⟩

theorem spanFG_iUnion_taylorCoeffsOfDegreeLE_span (hC : CoeffSpanFGOfFiniteLevel vk) (hM : MoveOfLevelMapsToFiniteLevel vk) {R : Subalgebra vk.integer K} (hR : IsPoint R ∨ GlobalPrincipalization.IsAffineChart R)
    (τ : K →ₐ[k] MvPowerSeries σ K) (hlev : MapsFieldOfDefinitionToPowerSeries vk ⇑τ) (hk : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f))
    {T : Set K} (hT : T.Finite) (hTR : T ⊆ R) : SpanFG R (⋃ n, taylorCoeffsOfDegreeLE (⇑τ) (span R T) n) := by
  choose! S hSf hS using fun t (ht : t ∈ T) => hC hR (hM τ hlev t) (hk t (hTR ht))
  refine ⟨⋃ t ∈ T, S t, hT.biUnion hSf, ?_⟩
  apply Set.Subset.antisymm
  · refine SetLike.coe_subset_coe.2 (Submodule.span_le.2 (Set.iUnion₂_subset fun t ht => ?_))
    have h1 : S t ⊆ span R (Set.range fun d => coeff d (τ t)) := by
      rw [← hS t ht]; exact Submodule.subset_span
    refine h1.trans (SetLike.coe_subset_coe.2 (Submodule.span_le.2 ?_))
    rintro _ ⟨d, rfl⟩
    exact Submodule.subset_span (Set.mem_iUnion.2 ⟨d.degree, t, Submodule.subset_span ht, d, le_rfl, rfl⟩)
  · refine SetLike.coe_subset_coe.2 (Submodule.span_le.2 (Set.iUnion_subset fun n => ?_))
    refine (taylorCoeffsOfDegreeLE_span_subset_span τ hk T n).trans (SetLike.coe_subset_coe.2 (Submodule.span_le.2 ?_))
    rintro _ ⟨t, ht, d, -, rfl⟩
    have h2 : coeff d (τ t) ∈ span R (S t) := by
      rw [hS t ht]; exact Submodule.subset_span ⟨d, rfl⟩
    exact Submodule.span_mono (Set.subset_biUnion_of_mem (u := S) ht) h2

theorem spanFG_iUnion_taylorCoeffsOfDegreeLE (hC : CoeffSpanFGOfFiniteLevel vk) (hM : MoveOfLevelMapsToFiniteLevel vk) {R : Subalgebra vk.integer K} (hR : IsPoint R ∨ GlobalPrincipalization.IsAffineChart R)
    (τ : K →ₐ[k] MvPowerSeries σ K) (hlev : MapsFieldOfDefinitionToPowerSeries vk ⇑τ) (hk : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f))
    {T : Set K} (hT : T.Finite) (hTR : T ⊆ R) : SpanFG R (⋃ n, taylorCoeffsOfDegreeLE (⇑τ) T n) := by
  choose! S hSf hS using fun t (ht : t ∈ T) => hC hR (hM τ hlev t) (hk t (hTR ht))
  refine ⟨⋃ t ∈ T, S t, hT.biUnion hSf, ?_⟩
  apply Set.Subset.antisymm
  · refine SetLike.coe_subset_coe.2 (Submodule.span_le.2 (Set.iUnion₂_subset fun t ht => ?_))
    have h1 : S t ⊆ span R (Set.range fun d => coeff d (τ t)) := by
      rw [← hS t ht]; exact Submodule.subset_span
    refine h1.trans (SetLike.coe_subset_coe.2 (Submodule.span_le.2 ?_))
    rintro _ ⟨d, rfl⟩
    exact Submodule.subset_span (Set.mem_iUnion.2 ⟨d.degree, t, ht, d, le_rfl, rfl⟩)
  · refine SetLike.coe_subset_coe.2 (Submodule.span_le.2 (Set.iUnion_subset fun n => ?_))
    rintro _ ⟨t, ht, d, -, rfl⟩
    have h2 : coeff d (τ t) ∈ span R (S t) := by
      rw [hS t ht]; exact Submodule.subset_span ⟨d, rfl⟩
    exact Submodule.span_mono (Set.subset_biUnion_of_mem (u := S) ht) h2

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.TaylorCoeffSpan
