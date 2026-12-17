import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ResiduePBasis
open scoped NNReal
open MvPolynomial

set_option synthInstance.maxHeartbeats 200000

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NearFibers

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {K' : Subfield M} {e : ℕ} {s : Fin e → M}

variable (K' s) in
def SingularSet (h : MvPolynomial (Fin e) K') (δ k v : ℕ) (x : M) : Prop :=
  ∃ Y : MvPolynomial (Fin e) K', Y.totalDegree ≤ k * δ + v ∧ x = aeval s Y / aeval s h ^ k

section
variable {h : MvPolynomial (Fin e) K'} {δ : ℕ}

lemma isBounded_raise (hh : aeval s h ≠ 0) (hδ : h.totalDegree ≤ δ) {k v : ℕ} {x : M}
    (hx : SingularSet K' s h δ k v x) {k' : ℕ} (hk : k ≤ k') : SingularSet K' s h δ k' v x := by
  obtain ⟨Y, hY, rfl⟩ := hx
  obtain ⟨j, rfl⟩ : ∃ j, k' = k + j := ⟨k' - k, by omega⟩
  refine ⟨Y * h ^ j, ?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    refine (add_le_add hY ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hδ))).trans ?_
    apply le_of_eq; ring
  · rw [map_mul, map_pow, pow_add, mul_div_mul_right _ _ (pow_ne_zero _ hh)]

lemma isBounded_mono {k v v' : ℕ} {x : M} (hx : SingularSet K' s h δ k v x) (hv : v ≤ v') :
    SingularSet K' s h δ k v' x := by
  obtain ⟨Y, hY, rfl⟩ := hx
  exact ⟨Y, hY.trans (by omega), rfl⟩

lemma isBounded_zero (k v : ℕ) : SingularSet K' s h δ k v 0 := ⟨0, by simp, by simp⟩

lemma isBounded_one : SingularSet K' s h δ 0 0 1 := ⟨1, by simp, by simp⟩

lemma isBounded_add {k v : ℕ} {x x' : M}
    (hx : SingularSet K' s h δ k v x) (hx' : SingularSet K' s h δ k v x') : SingularSet K' s h δ k v (x + x') := by
  obtain ⟨Y, hY, rfl⟩ := hx
  obtain ⟨Y', hY', rfl⟩ := hx'
  exact ⟨Y + Y', (totalDegree_add _ _).trans (max_le hY hY'), by rw [map_add, add_div]⟩

lemma isBounded_neg {k v : ℕ} {x : M} (hx : SingularSet K' s h δ k v x) : SingularSet K' s h δ k v (-x) := by
  obtain ⟨Y, hY, rfl⟩ := hx
  exact ⟨-Y, by rw [totalDegree_neg]; exact hY, by rw [map_neg, neg_div]⟩

lemma isBounded_mul {k v k' v' : ℕ} {x x' : M} (hx : SingularSet K' s h δ k v x) (hx' : SingularSet K' s h δ k' v' x') :
    SingularSet K' s h δ (k + k') (v + v') (x * x') := by
  obtain ⟨Y, hY, rfl⟩ := hx
  obtain ⟨Y', hY', rfl⟩ := hx'
  refine ⟨Y * Y', (totalDegree_mul _ _).trans ?_, ?_⟩
  · calc Y.totalDegree + Y'.totalDegree ≤ (k * δ + v) + (k' * δ + v') := add_le_add hY hY'
      _ = (k + k') * δ + (v + v') := by ring
  · rw [map_mul, pow_add, div_mul_div_comm]

lemma isBounded_pow {k v : ℕ} {x : M} (hx : SingularSet K' s h δ k v x) (n : ℕ) :
    SingularSet K' s h δ (n * k) (n * v) (x ^ n) := by
  induction n with
  | zero => simpa using (isBounded_one (K' := K') (s := s) (h := h) (δ := δ))
  | succ n ih =>
    have := isBounded_mul ih hx
    rw [← pow_succ] at this
    convert this using 2 <;> ring

lemma isBounded_const (t : K') {k v : ℕ} {x : M} (hx : SingularSet K' s h δ k v x) :
    SingularSet K' s h δ k v ((t : M) * x) := by
  obtain ⟨Y, hY, rfl⟩ := hx
  refine ⟨C t * Y, (totalDegree_mul _ _).trans (by rw [totalDegree_C]; simpa using hY), ?_⟩
  rw [map_mul, aeval_C, mul_div_assoc]; rfl

lemma isBounded_sum {k v : ℕ} {ι : Type*} (S : Finset ι)
    (f : ι → M) (hf : ∀ i ∈ S, SingularSet K' s h δ k v (f i)) : SingularSet K' s h δ k v (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using isBounded_zero (K' := K') (s := s) (h := h) (δ := δ) k v
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact isBounded_add (hf i (Finset.mem_insert_self i S))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NearFibers
