import Mathlib

open Polynomial

namespace Desingularization.NilpotentDerivations.SeparableTowers

section
variable {R K : Type*} [CommRing R] [Field K] (ι : R →+* K)

theorem mem_of_mem_subfieldClosure_of_finite_free_basis (hι : Function.Injective ι) {A O : Subring R} {d : ℕ}
    (e : Fin d → R) (he : ∀ i, e i ∈ O)
    (hspan : ∀ s ∈ O, ∃ c : Fin d → R, (∀ i, c i ∈ A) ∧ s = ∑ i, c i * e i)
    (hind : ∀ c : Fin d → R, (∀ i, c i ∈ A) → ∑ i, c i * e i = 0 → ∀ i, c i = 0)
    {s : R} (hs : s ∈ O) (hcl : ι s ∈ Subfield.closure (ι '' A)) : s ∈ A := by
  classical
  obtain ⟨y, hy, z, hz, hyz⟩ := Subfield.mem_closure_iff.1 hcl
  have hcl' : Subring.closure (ι '' (A : Set R)) = A.map ι := by
    rw [← Subring.coe_map, Subring.closure_eq]
  rw [hcl'] at hy hz
  obtain ⟨y', hy', rfl⟩ := Subring.mem_map.1 hy
  obtain ⟨z', hz', rfl⟩ := Subring.mem_map.1 hz
  by_cases hz0 : z' = 0
  · rw [hz0, map_zero, div_zero] at hyz
    have : s = 0 := hι (by rw [← hyz, map_zero])
    rw [this]; exact A.zero_mem
  have hιz : ι z' ≠ 0 := fun h => hz0 (hι (by rw [h, map_zero]))
  have hzs : z' * s = y' := by
    apply hι; rw [map_mul, ← hyz]; field_simp
  obtain ⟨c1, -, h1⟩ := hspan 1 O.one_mem
  obtain ⟨k⟩ : Nonempty (Fin d) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have : (1 : R) = 0 := by rw [h1]; exact Finset.sum_of_isEmpty _
    have := congrArg ι this
    rw [map_one, map_zero] at this
    exact one_ne_zero this
  obtain ⟨M, hM, hMe⟩ := hspan (s * e k) (O.mul_mem hs (he k))
  have hc := hind (fun i => z' * M i - if i = k then y' else 0) (fun i => by
      refine A.sub_mem (A.mul_mem hz' (hM i)) ?_
      split_ifs
      · exact hy'
      · exact A.zero_mem) (by
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, ← hMe, ite_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← hzs]
      ring) k
  simp only [if_true] at hc
  have hMk : M k = s := by
    apply hι
    have h2 : ι z' * ι (M k - s) = 0 := by
      rw [← map_mul, mul_sub, hzs, sub_eq_zero.1 hc, sub_self, map_zero]
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h hιz
    · rwa [map_sub, sub_eq_zero] at h
  rw [← hMk]; exact hM k

end

section
variable {F K : Type*} [Field F] [Field K] [Algebra F K]

theorem finite_setOf_le_of_finiteDimensional_isSeparable (N : IntermediateField F K) [FiniteDimensional F N] [Algebra.IsSeparable F N] :
    {M : IntermediateField F K | M ≤ N}.Finite := by
  have hfin : Finite (IntermediateField F N) :=
    (Field.exists_primitive_element_iff_finite_intermediateField F N).1
      ⟨inferInstance, Field.exists_primitive_element F N⟩
  refine (Set.finite_range (IntermediateField.lift (F := N))).subset ?_
  rintro M hM
  exact ⟨IntermediateField.restrict hM, IntermediateField.lift_restrict hM⟩

end

section
variable {F K : Type*} [Field F] [Field K] [Algebra F K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]

lemma isSeparable_of_pow_sub_mul_sub_eq_zero {N : IntermediateField F K} {x c b : K} (hc : c ∈ N) (hb : b ∈ N) (hc0 : c ≠ 0)
    (hx : x ^ p - c * x - b = 0) : IsSeparable N x := by
  set q : N[X] := X ^ p - C (⟨c, hc⟩ : N) * X - C ⟨b, hb⟩ with hq
  have hpN : ((p : ℕ) : N) = 0 := by
    apply Subtype.ext
    show ((p : ℕ) : K) = 0
    exact CharP.cast_eq_zero K p
  have hder : derivative q = - C (⟨c, hc⟩ : N) := by
    simp [hq, derivative_X_pow]
  have hsep : q.Separable := by
    rw [Polynomial.separable_def, hder]
    have hu : IsUnit (- C (⟨c, hc⟩ : N)) := by
      refine (isUnit_C.2 ?_).neg
      exact isUnit_iff_ne_zero.2 fun h => hc0 (congrArg Subtype.val h)
    exact ⟨0, ↑hu.unit⁻¹, by rw [zero_mul, zero_add]; exact hu.val_inv_mul⟩
  have hq0 : aeval x q = 0 := by
    simp [hq]; rw [← hx]
  exact hsep.of_dvd (minpoly.dvd N x hq0)

theorem subset_adjoin_finiteDimensional_isSeparable_of_root_tower {r : ℕ} (S : ℕ → Set K) (x : ℕ → K)
    (hr : S r ⊆ Set.range (algebraMap F K))
    (hstep : ∀ l < r, S l ⊆ Subring.closure (S (l + 1) ∪ {x l}))
    (hroot : ∀ l < r, ∃ c ∈ S (l + 1), ∃ b ∈ S (l + 1), c ≠ 0 ∧ x l ^ p - c * x l - b = 0) :
    S 0 ⊆ IntermediateField.adjoin F (x '' Set.Ico 0 r) ∧
      FiniteDimensional F (IntermediateField.adjoin F (x '' Set.Ico 0 r)) ∧
      Algebra.IsSeparable F (IntermediateField.adjoin F (x '' Set.Ico 0 r)) := by
  set N : ℕ → IntermediateField F K := fun l => IntermediateField.adjoin F (x '' Set.Ico l r) with hN
  have hmono : ∀ l, N (l + 1) ≤ N l := fun l =>
    IntermediateField.adjoin.mono _ _ _ (Set.image_mono (Set.Ico_subset_Ico_left (Nat.le_succ l)))
  have hxmem : ∀ l < r, x l ∈ N l := fun l hl =>
    IntermediateField.subset_adjoin _ _ ⟨l, ⟨le_rfl, hl⟩, rfl⟩
  have hSN : ∀ n l, r ≤ l + n → l ≤ r → S l ⊆ N l := by
    intro n
    induction n with
    | zero =>
      intro l h1 h2
      have : l = r := by omega
      subst this
      intro s hs
      obtain ⟨a, rfl⟩ := hr hs
      exact (N l).algebraMap_mem a
    | succ n ih =>
      intro l h1 h2
      rcases eq_or_lt_of_le h2 with h | h
      · subst h; exact ih l (by omega) le_rfl
      · intro s hs
        have := hstep l h hs
        refine (Subring.closure_le (t := (N l).toSubalgebra.toSubring)).2 ?_ this
        rintro y (hy | hy)
        · exact hmono l (ih (l + 1) (by omega) h hy)
        · rw [Set.mem_singleton_iff.1 hy]; exact hxmem l h
  have hsep : ∀ n i, r ≤ i + n → i < r → IsSeparable F (x i) := by
    intro n
    induction n with
    | zero => intro i h1 h2; omega
    | succ n ih =>
      intro i h1 h2
      have : Algebra.IsSeparable F (N (i + 1)) := by
        rw [IntermediateField.isSeparable_adjoin_iff_isSeparable]
        rintro y ⟨i', hi', rfl⟩
        exact ih i' (by have := hi'.1; omega) hi'.2
      obtain ⟨c, hc, b, hb, hc0, hx⟩ := hroot i h2
      have hS := hSN r (i + 1) (by omega) h2
      exact IsSeparable.of_algebra_isSeparable_of_isSeparable F (isSeparable_of_pow_sub_mul_sub_eq_zero p (hS hc) (hS hb) hc0 hx)
  have hall : ∀ y ∈ x '' Set.Ico 0 r, IsSeparable F y := by
    rintro y ⟨i, hi, rfl⟩
    exact hsep r i (by omega) hi.2
  have : Finite (x '' Set.Ico 0 r) := ((Set.finite_Ico 0 r).image x).to_subtype
  refine ⟨hSN r 0 (by omega) (Nat.zero_le _), ?_, ?_⟩
  · exact IntermediateField.finiteDimensional_adjoin fun y hy => (hall y hy).isIntegral
  · exact (IntermediateField.isSeparable_adjoin_iff_isSeparable F K).2 hall

end

end Desingularization.NilpotentDerivations.SeparableTowers
