import Desingularization.SemistableReduction.SeriesFamilies.WeightZeroIdealDefs
namespace Desingularization.SemistableReduction.BallFamilies.IntegralClosurePowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma mem_spanIn_singleton {R : Subalgebra k K} {x y : K} : x ∈ Desingularization.LogRegularModels.spanIn R {y} ↔ ∃ r ∈ R, x = r * y := by
  unfold Desingularization.LogRegularModels.spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, by rw [Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, by rw [Subalgebra.smul_def, smul_eq_mul]⟩

lemma mem_spanIn_of_mem {R : Subalgebra k K} {S : Set K} {x : K} (h : x ∈ S) : x ∈ Desingularization.LogRegularModels.spanIn R S :=
  Submodule.subset_span h

lemma mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {r x : K} (hr : r ∈ R) (h : x ∈ Desingularization.LogRegularModels.spanIn R S) :
    r * x ∈ Desingularization.LogRegularModels.spanIn R S := by
  have h' := Submodule.smul_mem (Submodule.span R S) (⟨r, hr⟩ : R) h
  rwa [Subalgebra.smul_def] at h'

lemma spanIn_spanIn_subset {R R' : Subalgebra k K} (h : R ≤ R') {S : Set K} :
    Desingularization.LogRegularModels.spanIn R' (Desingularization.LogRegularModels.spanIn R S) ⊆ Desingularization.LogRegularModels.spanIn R' S := by
  unfold Desingularization.LogRegularModels.spanIn
  intro x hx
  refine (Submodule.span_le.mpr ?_) hx
  intro y hy
  change y ∈ Submodule.span R S at hy
  induction hy using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span hz
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul r y _ hy =>
    have e : r • y = (⟨r, h r.2⟩ : R') • y := rfl
    rw [e]
    exact Submodule.smul_mem _ _ hy

lemma map_mem_spanIn_image (i : K →ₐ[k] K') {R : Subalgebra k K} {O : Subalgebra k K'} (h : R ≤ O.comap i) {S : Set K}
    {x : K} (hx : x ∈ Desingularization.LogRegularModels.spanIn R S) : i x ∈ Desingularization.LogRegularModels.spanIn O (i '' S) := by
  unfold Desingularization.LogRegularModels.spanIn at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add y z _ _ hy hz =>
    rw [map_add]
    exact Submodule.add_mem _ hy hz
  | smul r y _ hy =>
    have e : i (r • y) = i (r : K) * i y := by rw [← map_mul]; rfl
    rw [e]
    have hr : i (r : K) ∈ O := h r.2
    have h' := Submodule.smul_mem (Submodule.span O (i '' S)) (⟨i r, hr⟩ : O) hy
    rwa [Subalgebra.smul_def] at h'

lemma isUnit_map_iff (i : K →ₐ[k] K') {R : Subalgebra k K} {x : K} : Desingularization.LogRegularModels.IsUnitIn (R.map i) (i x) ↔ Desingularization.LogRegularModels.IsUnitIn R x := by
  have hinj : Function.Injective i := i.toRingHom.injective
  have hm : ∀ y, i y ∈ R.map i ↔ y ∈ R := fun y => by
    rw [Subalgebra.mem_map]
    exact ⟨fun ⟨z, hz, he⟩ => by rwa [← hinj he], fun hy => ⟨y, hy, rfl⟩⟩
  unfold Desingularization.LogRegularModels.IsUnitIn
  rw [← map_inv₀, hm, hm, map_ne_zero]

lemma isUnit_comap_iff (i : K →ₐ[k] K') {R' : Subalgebra k K'} {x : K} : Desingularization.LogRegularModels.IsUnitIn (R'.comap i) x ↔ Desingularization.LogRegularModels.IsUnitIn R' (i x) := by
  unfold Desingularization.LogRegularModels.IsUnitIn
  rw [Subalgebra.mem_comap, Subalgebra.mem_comap, map_inv₀, map_ne_zero]

lemma isValuationSubalgebra_comap (i : K →ₐ[k] K') {O : Subalgebra k K'} (hO : IsValuationSubalgebra O) : IsValuationSubalgebra (O.comap i) := by
  intro x
  rcases hO (i x) with h | h
  · exact Or.inl h
  · right
    rw [Subalgebra.mem_comap, map_inv₀]
    exact h

lemma dominates_trans {R S T : Subalgebra k K} (h1 : Desingularization.LogRegularModels.Dominates T S) (h2 : Desingularization.LogRegularModels.Dominates S R) : Desingularization.LogRegularModels.Dominates T R :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

lemma mem_of_pow_mem_of_isValuationSubalgebra {O : Subalgebra k K} (hO : IsValuationSubalgebra O) {x : K} {M : ℕ} (hM : 0 < M) (hx : x ^ M ∈ O) : x ∈ O := by
  rcases hO x with h | h
  · exact h
  by_cases hx0 : x = 0
  · rw [hx0]
    exact O.zero_mem
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  have e : x = x ^ (m + 1) * x⁻¹ ^ m := by
    rw [pow_succ, inv_pow, mul_comm (x ^ m) x, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hx0), mul_one]
  rw [e]
  exact O.mul_mem hx (O.pow_mem h m)

lemma normalize_le_of_isValuationSubalgebra (hB : SubalgebraSpectrumProperties k) {C O : Subalgebra k K} (hO : IsValuationSubalgebra O) (h : C ≤ O) : Desingularization.LogRegularModels.normalization C ≤ O := by
  unfold Desingularization.LogRegularModels.normalization
  rw [Algebra.adjoin_le_iff]
  intro x hx
  exact (hB.normal_val.mp hx) O hO h

lemma le_normalize (C : Subalgebra k K) : C ≤ Desingularization.LogRegularModels.normalization C := by
  intro x hx
  unfold Desingularization.LogRegularModels.normalization
  apply Algebra.subset_adjoin
  show IsIntegral C x
  exact isIntegral_algebraMap (R := C) (A := K) (x := ⟨x, hx⟩)

lemma le_of_mem_spec {C R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec C) : C ≤ R := by
  obtain ⟨p, _, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

end
end Desingularization.SemistableReduction.BallFamilies.IntegralClosurePowers
