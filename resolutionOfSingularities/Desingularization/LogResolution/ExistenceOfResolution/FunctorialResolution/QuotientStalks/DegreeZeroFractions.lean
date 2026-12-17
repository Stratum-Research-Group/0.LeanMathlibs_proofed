import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.UnitWeights
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalks.DegreeZeroFractions
open DirectSum

universe u

section

section
variable {R : Type u} [CommRing R] (𝒜 : ℤ → AddSubgroup R) [GradedRing 𝒜]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalks.exists_degree_zero_fraction_of_mul_eq {r0 : ℕ} (hr : 1 ≤ r0) {w : R} (hw : IsUnit w) (hwd : w ∈ 𝒜 (-(r0 : ℤ)))
    (P : Ideal R) [P.IsPrime] {l : ℤ} {a b e y : R} (ha : a ∈ 𝒜 l) (hb : b ∈ 𝒜 l) (he : e ∉ P)
    (h : e * a = b * y) : ∃ N D : R, N ∈ 𝒜 0 ∧ D ∈ 𝒜 0 ∧ D ∉ P ∧ D * a = b * N := by
  classical
  obtain ⟨j, hj⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.exists_decompose_not_mem_of_not_mem 𝒜 P he
  obtain ⟨W, hWu, hW⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.exists_unit_of_weight_multiple 𝒜 hw hwd (-j)
  set ej := (decompose 𝒜 e j : R) with hejdef
  set yj := (decompose 𝒜 y j : R) with hyjdef
  have hej : ej ∈ 𝒜 j := SetLike.coe_mem _
  have hyj : yj ∈ 𝒜 j := SetLike.coe_mem _
  have key : ej * a = b * yj := by
    have h1 := congrArg (fun t => (decompose 𝒜 t (j + l) : R)) h
    simp only at h1
    rw [coe_decompose_mul_add_of_right_mem 𝒜 ha, add_comm j l,
      coe_decompose_mul_add_of_left_mem 𝒜 hb] at h1
    exact h1
  refine ⟨yj * ej ^ (r0 - 1) * W, ej ^ r0 * W, ?_, ?_, ?_, ?_⟩
  · have := SetLike.mul_mem_graded (SetLike.mul_mem_graded hyj (SetLike.pow_mem_graded (r0 - 1) hej)) hW
    convert this using 2
    rw [nsmul_eq_mul]
    push_cast [Nat.cast_sub hr]
    ring
  · have := SetLike.mul_mem_graded (SetLike.pow_mem_graded r0 hej) hW
    convert this using 2
    rw [nsmul_eq_mul]; ring
  · intro hm
    rcases (‹P.IsPrime›.mem_or_mem hm) with h1 | h1
    · exact hj (‹P.IsPrime›.mem_of_pow_mem _ h1)
    · exact ‹P.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 hWu)
  · have hr' : r0 = (r0 - 1) + 1 := by omega
    calc ej ^ r0 * W * a = (ej * a) * ej ^ (r0 - 1) * W := by
          conv_lhs => rw [hr', pow_succ]
          ring
      _ = b * (yj * ej ^ (r0 - 1) * W) := by rw [key]; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalks.comap_map_eq_of_degree_zero_range {A : Type u} [CommRing A] (f : A →+* R) (hf : Function.Injective f)
    (h0 : ∀ r : R, r ∈ 𝒜 0 ↔ ∃ t : A, f t = r) (p : Ideal A) : (p.map f).comap f = p := by
  classical
  refine le_antisymm ?_ Ideal.le_comap_map
  intro r hr
  rw [Ideal.mem_comap, Ideal.map] at hr
  obtain ⟨n, c, g, hsum⟩ := Submodule.mem_span_set'.1 hr
  have hg : ∀ i, ∃ t ∈ p, f t = (g i : R) := fun i => by
    obtain ⟨t, ht, e⟩ := (g i).2
    exact ⟨t, ht, e⟩
  choose t ht hte using hg
  have hc : ∀ i, ∃ s : A, f s = (decompose 𝒜 (c i) 0 : R) := fun i => (h0 _).1 (SetLike.coe_mem _)
  choose s hs using hc
  have hr0 : f r ∈ 𝒜 0 := (h0 _).2 ⟨r, rfl⟩
  have e1 : f r = GradedRing.proj 𝒜 0 (f r) := by
    rw [GradedRing.proj_apply, decompose_of_mem_same 𝒜 hr0]
  conv_rhs at e1 => rw [← hsum, map_sum]
  have e2 : f r = f (∑ i, s i * t i) := by
    rw [e1, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, ← hte i, GradedRing.proj_apply,
      coe_decompose_mul_of_right_mem_zero 𝒜 ((h0 _).2 ⟨t i, rfl⟩), map_mul f, hs i]
  rw [hf e2]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (ht i)

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalks.DegreeZeroFractions
