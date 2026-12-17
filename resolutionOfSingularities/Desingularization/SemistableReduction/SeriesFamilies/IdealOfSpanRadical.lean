import Desingularization.SemistableReduction.SeriesFamilies.CubeLiftDefs
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.HomogeneousPrincipalCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem apply_mem_map_iff (i : K →ₐ[k] K') (R : Subalgebra k K) (f : K) : i f ∈ R.map i ↔ f ∈ R := by
  constructor
  · rintro ⟨y, hy, h⟩
    rwa [i.toRingHom.injective h] at hy
  · intro h
    exact ⟨f, h, rfl⟩

theorem isUnitIn_map_iff (i : K →ₐ[k] K') (R : Subalgebra k K) (f : K) : Desingularization.LogRegularModels.IsUnitIn (R.map i) (i f) ↔ Desingularization.LogRegularModels.IsUnitIn R f := by
  unfold Desingularization.LogRegularModels.IsUnitIn
  rw [apply_mem_map_iff, ← map_inv₀, apply_mem_map_iff, map_ne_zero]

theorem isUnitIn_comap_iff (i : K →ₐ[k] K') (R' : Subalgebra k K') (f : K) : Desingularization.LogRegularModels.IsUnitIn (R'.comap i) f ↔ Desingularization.LogRegularModels.IsUnitIn R' (i f) := by
  unfold Desingularization.LogRegularModels.IsUnitIn
  simp only [Subalgebra.mem_comap, map_inv₀, map_ne_zero]

theorem dominates_comap_of_dominates_map (i : K →ₐ[k] K') {R' : Subalgebra k K'} {R : Subalgebra k K} (h : Desingularization.LogRegularModels.Dominates R' (R.map i)) :
    Desingularization.LogRegularModels.Dominates (R'.comap i) R := by
  refine ⟨fun x hx => h.1 ((apply_mem_map_iff i R x).2 hx), fun f hf => ?_⟩
  have h2 : i f ∈ Desingularization.LogRegularModels.nonUnits R' :=
    h.2 ⟨(apply_mem_map_iff i R f).2 hf.1, fun hu => hf.2 ((isUnitIn_map_iff i R f).1 hu)⟩
  exact ⟨h2.1, fun hu => h2.2 ((isUnitIn_comap_iff i R' f).1 hu)⟩

theorem dominates_comap_of_dominates_of_dominates_map (i : K →ₐ[k] K') {O R' : Subalgebra k K'} {R : Subalgebra k K}
    (hO : Desingularization.LogRegularModels.Dominates O R') (h : Desingularization.LogRegularModels.Dominates R' (R.map i)) : Desingularization.LogRegularModels.Dominates (O.comap i) R := by
  have h' : Desingularization.LogRegularModels.Dominates O (R.map i) := ⟨h.1.trans hO.1, h.2.trans hO.2⟩
  exact dominates_comap_of_dominates_map i h'

theorem mem_comap_or_inv_mem_comap (i : K →ₐ[k] K') {O : Subalgebra k K'} (hO : ∀ x : K', x ∈ O ∨ x⁻¹ ∈ O) :
    ∀ x : K, x ∈ O.comap i ∨ x⁻¹ ∈ O.comap i := by
  intro x
  rcases hO (i x) with h | h
  · exact Or.inl h
  · right
    show i x⁻¹ ∈ O
    rw [map_inv₀]
    exact h

theorem le_of_mem_spec (hB : SubalgebraSpectrumProperties k) {L : Type u} [Field L] [Algebra k L] {A R : Subalgebra k L} (h : R ∈ Desingularization.LogRegularModels.spec A) :
    A ≤ R := (hB.spec_iff.1 h).2.1

theorem le_normalize {L : Type u} [Field L] [Algebra k L] (A : Subalgebra k L) : A ≤ Desingularization.LogRegularModels.normalization A := by
  intro x hx
  exact Algebra.subset_adjoin (isIntegral_algebraMap (R := A) (x := ⟨x, hx⟩))

theorem spanIn_image_spanIn (i : K →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'} (hR : R.map i ≤ R')
    (S : Set K) : Desingularization.LogRegularModels.spanIn R' (i '' Desingularization.LogRegularModels.spanIn R S) = Desingularization.LogRegularModels.spanIn R' (i '' S) := by
  apply Set.Subset.antisymm
  · intro y hy
    refine (Submodule.span_le (p := Submodule.span R' (i '' S))).2 ?_ hy
    rintro _ ⟨x, hx, rfl⟩
    change x ∈ Submodule.span R S at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
      have hr : i r ∈ R' := hR ((apply_mem_map_iff i R r).2 r.2)
      have hm := Submodule.smul_mem (Submodule.span R' (i '' S)) (⟨i r, hr⟩ : R') hx
      rwa [Subalgebra.smul_def] at hm
  · intro y hy
    exact Submodule.span_mono (Set.image_mono (fun x hx => Submodule.subset_span hx)) hy

theorem spanIn_image_spanIn_singleton (i : K →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'} (hR : R.map i ≤ R')
    (g : K) : Desingularization.LogRegularModels.spanIn R' (i '' Desingularization.LogRegularModels.spanIn R {g}) = Desingularization.LogRegularModels.spanIn R' {i g} := by
  rw [spanIn_image_spanIn i hR, Set.image_singleton]

def idealOfSpan (R : Subalgebra k K) (T : Set K) : Ideal R :=
  (Submodule.span R T).comap (Algebra.linearMap R K)

theorem mem_idealOfSpan_iff {R : Subalgebra k K} {T : Set K} (x : R) : x ∈ idealOfSpan R T ↔ (x : K) ∈ Desingularization.LogRegularModels.spanIn R T := Iff.rfl

theorem mem_radical_iff_mem_radical_idealOfSpan {R : Subalgebra k K} {T : Set K} (x : R) : (x : K) ∈ Desingularization.LogRegularModels.radical R T ↔ x ∈ (idealOfSpan R T).radical := by
  constructor
  · rintro ⟨-, n, hn⟩
    exact ⟨n, by rw [mem_idealOfSpan_iff]; simpa using hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨x.2, n, by rw [mem_idealOfSpan_iff] at hn; simpa using hn⟩

theorem spanIn_subset_radical_of_subset {R : Subalgebra k K} {S T : Set K} (h : S ⊆ Desingularization.LogRegularModels.radical R T) : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.radical R T := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact ⟨zero_mem _, 1, by simp; exact zero_mem _⟩
  | add x y _ _ hx hy =>
    have hx' := (mem_radical_iff_mem_radical_idealOfSpan (T := T) ⟨x, hx.1⟩).1 hx
    have hy' := (mem_radical_iff_mem_radical_idealOfSpan (T := T) ⟨y, hy.1⟩).1 hy
    have hs := (mem_radical_iff_mem_radical_idealOfSpan (T := T) (⟨x, hx.1⟩ + ⟨y, hy.1⟩)).2 (Ideal.add_mem _ hx' hy')
    simpa using hs
  | smul r x _ hx =>
    have hx' := (mem_radical_iff_mem_radical_idealOfSpan (T := T) ⟨x, hx.1⟩).1 hx
    have hs := (mem_radical_iff_mem_radical_idealOfSpan (T := T) (r * ⟨x, hx.1⟩)).2 (Ideal.mul_mem_left _ r hx')
    rw [Subalgebra.smul_def]
    simpa using hs

theorem apply_mem_radical_spanIn_image_of_mem_radical (i : K →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'} (hR : R.map i ≤ R')
    {T : Set K} {f : K} (hf : f ∈ Desingularization.LogRegularModels.radical R T) : i f ∈ Desingularization.LogRegularModels.radical R' (Desingularization.LogRegularModels.spanIn R' (i '' T)) := by
  obtain ⟨hfR, n, hn⟩ := hf
  refine ⟨hR ((apply_mem_map_iff i R f).2 hfR), n, ?_⟩
  have h1 : i (f ^ n) ∈ i '' Desingularization.LogRegularModels.spanIn R T := ⟨_, hn, rfl⟩
  rw [map_pow] at h1
  have h2 : i f ^ n ∈ Desingularization.LogRegularModels.spanIn R' (i '' Desingularization.LogRegularModels.spanIn R T) := Submodule.subset_span h1
  rw [spanIn_image_spanIn i hR T] at h2
  change _ ∈ Desingularization.LogRegularModels.spanIn R' (Desingularization.LogRegularModels.spanIn R' (i '' T))
  unfold Desingularization.LogRegularModels.spanIn at h2 ⊢
  rw [Submodule.span_eq]
  exact h2

theorem ne_zero_of_spanIn_eq_spanIn_singleton {R : Subalgebra k K} {S : Set K} {g : K} (h : Desingularization.LogRegularModels.spanIn R S = Desingularization.LogRegularModels.spanIn R {g})
    (hS : ∃ f ∈ S, f ≠ 0) : g ≠ 0 := by
  rintro rfl
  obtain ⟨f, hf, hf0⟩ := hS
  have hm : f ∈ Desingularization.LogRegularModels.spanIn R S := Submodule.subset_span hf
  rw [h] at hm
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (show f ∈ Submodule.span R {(0:K)} from hm)
  exact hf0 (by rw [← ha]; simp)

end Desingularization.SemistableReduction.BallFamilies.HomogeneousPrincipalCharts
