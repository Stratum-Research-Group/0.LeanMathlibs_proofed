import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeFamily
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.HomogeneousPrincipalCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem apply_mem_map_iff (i : K →ₐ[k] K') (R : Subalgebra k K) (f : K) : i f ∈ R.map i ↔ f ∈ R := by
  constructor
  · rintro ⟨y, hy, h⟩
    rwa [i.toRingHom.injective h] at hy
  · intro h
    exact ⟨f, h, rfl⟩

theorem isUnitIn_map_iff (i : K →ₐ[k] K') (R : Subalgebra k K) (f : K) : IsUnitIn (R.map i) (i f) ↔ IsUnitIn R f := by
  unfold IsUnitIn
  rw [apply_mem_map_iff, ← map_inv₀, apply_mem_map_iff, map_ne_zero]

theorem isUnitIn_comap_iff (i : K →ₐ[k] K') (R' : Subalgebra k K') (f : K) : IsUnitIn (R'.comap i) f ↔ IsUnitIn R' (i f) := by
  unfold IsUnitIn
  simp only [Subalgebra.mem_comap, map_inv₀, map_ne_zero]

theorem dominates_comap_of_dominates_map (i : K →ₐ[k] K') {R' : Subalgebra k K'} {R : Subalgebra k K} (h : Dominates R' (R.map i)) :
    Dominates (R'.comap i) R := by
  refine ⟨fun x hx => h.1 ((apply_mem_map_iff i R x).2 hx), fun f hf => ?_⟩
  have h2 : i f ∈ nonUnitsIn R' :=
    h.2 ⟨(apply_mem_map_iff i R f).2 hf.1, fun hu => hf.2 ((isUnitIn_map_iff i R f).1 hu)⟩
  exact ⟨h2.1, fun hu => h2.2 ((isUnitIn_comap_iff i R' f).1 hu)⟩

theorem dominates_comap_of_dominates_of_dominates_map (i : K →ₐ[k] K') {O R' : Subalgebra k K'} {R : Subalgebra k K}
    (hO : Dominates O R') (h : Dominates R' (R.map i)) : Dominates (O.comap i) R := by
  have h' : Dominates O (R.map i) := ⟨h.1.trans hO.1, h.2.trans hO.2⟩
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

theorem le_of_mem_spec (hB : SubalgebraSpecProperties k) {L : Type u} [Field L] [Algebra k L] {A R : Subalgebra k L} (h : R ∈ spec A) :
    A ≤ R := (hB.spec_iff.1 h).2.1

theorem le_normalization {L : Type u} [Field L] [Algebra k L] (A : Subalgebra k L) : A ≤ GlobalPresentations.normalization A := by
  intro x hx
  exact Algebra.subset_adjoin (isIntegral_algebraMap (R := A) (x := ⟨x, hx⟩))

theorem spanIn_image_spanIn (i : K →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'} (hR : R.map i ≤ R')
    (S : Set K) : spanIn R' (i '' spanIn R S) = spanIn R' (i '' S) := by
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
    (g : K) : spanIn R' (i '' spanIn R {g}) = spanIn R' {i g} := by
  rw [spanIn_image_spanIn i hR, Set.image_singleton]

def idealOfSpan (R : Subalgebra k K) (T : Set K) : Ideal R :=
  (Submodule.span R T).comap (Algebra.linearMap R K)

theorem mem_idealOfSpan {R : Subalgebra k K} {T : Set K} (x : R) : x ∈ idealOfSpan R T ↔ (x : K) ∈ spanIn R T := Iff.rfl

theorem mem_radicalIn_iff {R : Subalgebra k K} {T : Set K} (x : R) : (x : K) ∈ radicalIn R T ↔ x ∈ (idealOfSpan R T).radical := by
  constructor
  · rintro ⟨-, n, hn⟩
    exact ⟨n, by rw [mem_idealOfSpan]; simpa using hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨x.2, n, by rw [mem_idealOfSpan] at hn; simpa using hn⟩

theorem spanIn_subset_radicalIn {R : Subalgebra k K} {S T : Set K} (h : S ⊆ radicalIn R T) : spanIn R S ⊆ radicalIn R T := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact ⟨zero_mem _, 1, by simp; exact zero_mem _⟩
  | add x y _ _ hx hy =>
    have hx' := (mem_radicalIn_iff (T := T) ⟨x, hx.1⟩).1 hx
    have hy' := (mem_radicalIn_iff (T := T) ⟨y, hy.1⟩).1 hy
    have hs := (mem_radicalIn_iff (T := T) (⟨x, hx.1⟩ + ⟨y, hy.1⟩)).2 (Ideal.add_mem _ hx' hy')
    simpa using hs
  | smul r x _ hx =>
    have hx' := (mem_radicalIn_iff (T := T) ⟨x, hx.1⟩).1 hx
    have hs := (mem_radicalIn_iff (T := T) (r * ⟨x, hx.1⟩)).2 (Ideal.mul_mem_left _ r hx')
    rw [Subalgebra.smul_def]
    simpa using hs

theorem apply_mem_radicalIn_spanIn_image (i : K →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'} (hR : R.map i ≤ R')
    {T : Set K} {f : K} (hf : f ∈ radicalIn R T) : i f ∈ radicalIn R' (spanIn R' (i '' T)) := by
  obtain ⟨hfR, n, hn⟩ := hf
  refine ⟨hR ((apply_mem_map_iff i R f).2 hfR), n, ?_⟩
  have h1 : i (f ^ n) ∈ i '' spanIn R T := ⟨_, hn, rfl⟩
  rw [map_pow] at h1
  have h2 : i f ^ n ∈ spanIn R' (i '' spanIn R T) := Submodule.subset_span h1
  rw [spanIn_image_spanIn i hR T] at h2
  change _ ∈ spanIn R' (spanIn R' (i '' T))
  unfold spanIn at h2 ⊢
  rw [Submodule.span_eq]
  exact h2

theorem ne_zero_of_spanIn_eq_spanIn_singleton {R : Subalgebra k K} {S : Set K} {g : K} (h : spanIn R S = spanIn R {g})
    (hS : ∃ f ∈ S, f ≠ 0) : g ≠ 0 := by
  rintro rfl
  obtain ⟨f, hf, hf0⟩ := hS
  have hmem : f ∈ spanIn R S := Submodule.subset_span hf
  rw [h] at hmem
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (show f ∈ Submodule.span R {(0:K)} from hmem)
  exact hf0 (by rw [← ha]; simp)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.HomogeneousPrincipalCharts
