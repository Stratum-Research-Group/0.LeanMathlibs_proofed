import Desingularization.BoundedPowerSeries.InvariantCoeffEval

universe u
namespace Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants

open Polynomial

section
variable {κ R : Type u} [Field κ] [CommRing R] [Algebra κ R]

def PowMulIsPolynomialIn (T : Subalgebra κ R) (a S g : R) : Prop :=
  ∃ (N : ℕ) (P : R[X]), (∀ k, P.coeff k ∈ T) ∧ a ^ N * g = P.eval S

def powMulIsPolynomialInSubalgebra (T : Subalgebra κ R) (a S : R) (ha : a ∈ T) : Subalgebra κ R where
  carrier := {g | PowMulIsPolynomialIn T a S g}
  mul_mem' := by
    rintro g g' ⟨N, P, hP, he⟩ ⟨N', P', hP', he'⟩
    refine ⟨N + N', P * P', fun k => ?_, ?_⟩
    · rw [coeff_mul]; exact T.sum_mem fun x _ => T.mul_mem (hP _) (hP' _)
    · rw [eval_mul, ← he, ← he']; ring
  add_mem' := by
    rintro g g' ⟨N, P, hP, he⟩ ⟨N', P', hP', he'⟩
    refine ⟨N + N', C (a ^ N') * P + C (a ^ N) * P', fun k => ?_, ?_⟩
    · rw [coeff_add, coeff_C_mul, coeff_C_mul]
      exact T.add_mem (T.mul_mem (T.pow_mem ha _) (hP _)) (T.mul_mem (T.pow_mem ha _) (hP' _))
    · rw [eval_add, eval_mul, eval_mul, eval_C, eval_C, ← he, ← he']; ring
  algebraMap_mem' := by
    intro r
    refine ⟨0, C (algebraMap κ R r), fun k => ?_, by simp⟩
    rw [coeff_C]; split_ifs
    · exact T.algebraMap_mem r
    · exact T.zero_mem

lemma exists_pow_mul_eq_eval_of_powMulIsPolynomialIn {T : Subalgebra κ R} {a S g : R} (ha : a ∈ T) (h : PowMulIsPolynomialIn T a S g) :
    ∃ N, ∀ N', N ≤ N' → ∃ P : R[X], (∀ k, P.coeff k ∈ T) ∧ a ^ N' * g = P.eval S := by
  obtain ⟨N, P, hP, he⟩ := h
  refine ⟨N, fun N' hN' => ⟨C (a ^ (N' - N)) * P, fun k => ?_, ?_⟩⟩
  · rw [coeff_C_mul]; exact T.mul_mem (T.pow_mem ha _) (hP k)
  · rw [eval_mul, eval_C, ← he, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hN']

variable [IsDomain R]

lemma exists_adjoin_invariants_powMulIsPolynomialIn (γ : R →ₐ[κ] R[X]) [Algebra.FiniteType κ R] (a S : R) (haI : a ∈ invariants γ)
    (hrep : ∀ g, ∃ (N : ℕ) (P : R[X]), (∀ k, P.coeff k ∈ invariants γ) ∧ a ^ N * g = P.eval S) :
    ∃ (n : ℕ) (x : Fin n → R), (∀ i, x i ∈ invariants γ) ∧ a ∈ Algebra.adjoin κ (Set.range x) ∧
      ∀ g, PowMulIsPolynomialIn (Algebra.adjoin κ (Set.range x)) a S g := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := κ) (A := R)
  choose N P hP he using hrep
  let Y : Finset R := insert a (s.biUnion fun x => (Finset.range ((P x).natDegree + 1)).image (P x).coeff)
  let x : Fin Y.card → R := fun i => (Y.equivFin.symm i : R)
  have hx : Set.range x = (Y : Set R) := by
    ext y; constructor
    · rintro ⟨i, rfl⟩; exact (Y.equivFin.symm i).2
    · intro hy; exact ⟨Y.equivFin ⟨y, hy⟩, by simp [x]⟩
  refine ⟨Y.card, x, fun i => ?_, ?_, fun g => ?_⟩
  · have := (Y.equivFin.symm i).2
    simp only [Y, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image] at this
    rcases this with h | ⟨y, -, k, -, hk⟩
    · show (Y.equivFin.symm i : R) ∈ invariants γ; rw [h]; exact haI
    · show (Y.equivFin.symm i : R) ∈ invariants γ; rw [← hk]; exact hP y k
  · rw [hx]; exact Algebra.subset_adjoin (Finset.mem_insert_self _ _)
  · have key : ∀ y ∈ Y, y ∈ Algebra.adjoin κ (Set.range x) := fun y hy => by
      rw [hx]; exact Algebra.subset_adjoin hy
    have haT : a ∈ Algebra.adjoin κ (Set.range x) := key _ (Finset.mem_insert_self _ _)
    have hle : Algebra.adjoin κ (s : Set R) ≤ powMulIsPolynomialInSubalgebra (Algebra.adjoin κ (Set.range x)) a S haT := by
      rw [Algebra.adjoin_le_iff]
      intro y hy
      refine ⟨N y, P y, fun k => ?_, he y⟩
      by_cases hk : k ≤ (P y).natDegree
      · apply key
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨y, hy,
          Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), rfl⟩⟩)
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact Subalgebra.zero_mem _
    exact hle (hs ▸ Algebra.mem_top)

end

section
variable {R : Type u} [CommRing R] {p : ℕ} [hp : Fact p.Prime] [CharP R p]

lemma coeff_pow_char (P : R[X]) (n : ℕ) :
    (P ^ p).coeff n = if p ∣ n then (P.coeff (n / p)) ^ p else 0 := by
  rw [← map_frobenius_expand, coeff_map, coeff_expand hp.out.pos]
  split_ifs <;> simp [frobenius_def, zero_pow hp.out.ne_zero]

end
end Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants
