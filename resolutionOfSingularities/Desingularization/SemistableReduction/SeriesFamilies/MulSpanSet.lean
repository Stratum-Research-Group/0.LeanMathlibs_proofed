import Desingularization.SemistableReduction.SeriesFamilies.StableWallQuotientIdeal
namespace Desingularization.SemistableReduction.BallFamilies.WallQuotient
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def mulSpanSet (R : Subalgebra k K) (T₁ T₂ : Set K) : Set K :=
  {x | ∃ y ∈ Desingularization.LogRegularModels.spanIn R T₁, ∃ z ∈ Desingularization.LogRegularModels.spanIn R T₂, x = y * z}

lemma spanIn_spanIn_mulSpanSet {R S : Subalgebra k K} (hRS : R ≤ S) (T₁ T₂ : Set K) :
    Desingularization.LogRegularModels.spanIn S (Desingularization.LogRegularModels.spanIn R (mulSpanSet R T₁ T₂)) =
      ((Submodule.span S T₁ * Submodule.span S T₂ : Submodule S K) : Set K) := by
  rw [spanIn_spanIn_of_le hRS, Submodule.span_mul_span]
  unfold Desingularization.LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x ⟨y, hy, z, hz, rfl⟩
    rw [← Submodule.span_mul_span]
    exact Submodule.mul_mem_mul (spanIn_subset_spanIn_of_le hRS subset_spanIn hy) (spanIn_subset_spanIn_of_le hRS subset_spanIn hz)
  · rw [Submodule.span_le]
    rintro x ⟨y, hy, z, hz, rfl⟩
    exact Submodule.subset_span ⟨y, subset_spanIn hy, z, subset_spanIn hz, rfl⟩

lemma span_singleton_mul_span_singleton {S : Subalgebra k K} (g f : K) :
    (Submodule.span S {g} * Submodule.span S {f} : Submodule S K) = Submodule.span S {g * f} := by
  rw [Submodule.span_mul_span, Set.singleton_mul_singleton]

lemma spanIn_eq_iff_span_eq {S : Subalgebra k K} {T T' : Set K} :
    Desingularization.LogRegularModels.spanIn S T = Desingularization.LogRegularModels.spanIn S T' ↔ Submodule.span S T = Submodule.span S T' := by
  unfold Desingularization.LogRegularModels.spanIn
  exact SetLike.coe_set_eq

lemma le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec A) : A ≤ R := by
  obtain ⟨p, _, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

lemma le_normalize (C : Subalgebra k K) : C ≤ Desingularization.LogRegularModels.normalization C := by
  intro x hx
  exact Algebra.subset_adjoin (show IsIntegral C x from isIntegral_algebraMap (x := (⟨x, hx⟩ : C)))

lemma mem_of_mem_spec_normalize_adjoin {T : Set K} {R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (Algebra.adjoin k T)))
    {x : K} (hx : x ∈ T) : x ∈ R :=
  le_of_mem_spec h (le_normalize _ (Algebra.subset_adjoin hx))

lemma mem_map_iff (i : K →ₐ[k] K') {R : Subalgebra k K} {x : K} : i x ∈ R.map i ↔ x ∈ R := by
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, he⟩
    rwa [← i.toRingHom.injective he]
  · intro hx
    exact ⟨x, hx, rfl⟩

lemma isUnitIn_map_iff (i : K →ₐ[k] K') {R : Subalgebra k K} {x : K} : Desingularization.LogRegularModels.IsUnitIn (R.map i) (i x) ↔ Desingularization.LogRegularModels.IsUnitIn R x := by
  unfold Desingularization.LogRegularModels.IsUnitIn
  rw [← map_inv₀, mem_map_iff, mem_map_iff, map_ne_zero]

lemma dominates_comap_of_dominates_map (i : K →ₐ[k] K') {R' : Subalgebra k K'} {R : Subalgebra k K}
    (h : Desingularization.LogRegularModels.Dominates R' (R.map i)) : Desingularization.LogRegularModels.Dominates (R'.comap i) R := by
  refine ⟨fun x hx => id (h.1 ((mem_map_iff i).mpr hx)), ?_⟩
  rintro x ⟨hx, hu⟩
  have : i x ∈ Desingularization.LogRegularModels.nonUnits R' := h.2 ⟨(mem_map_iff i).mpr hx, fun h' => hu ((isUnitIn_map_iff i).mp h')⟩
  exact ⟨id this.1, fun h' => this.2 ((isUnitIn_comap_iff i).mp h')⟩

lemma div_pow_mem_of_mem_pow (i : K →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'} (hle : R.map i ≤ R')
    {P : Submodule R K} {μ : K'} (hP : ∀ p ∈ P, i p / μ ∈ R') :
    ∀ m : ℕ, ∀ x ∈ P ^ m, i x / μ ^ m ∈ R' := by
  intro m
  induction m with
  | zero =>
    intro x hx
    rw [pow_zero, Submodule.mem_one] at hx
    obtain ⟨y, rfl⟩ := hx
    rw [pow_zero, div_one]
    exact hle ((mem_map_iff i).mpr y.2)
  | succ m ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro y hy z hz
      rw [map_mul, pow_succ, ← div_mul_div_comm]
      exact R'.mul_mem (ih y hy) (hP z hz)
    · intro y z hy hz
      rw [map_add, add_div]
      exact R'.add_mem hy hz

end Desingularization.SemistableReduction.BallFamilies.WallQuotient
