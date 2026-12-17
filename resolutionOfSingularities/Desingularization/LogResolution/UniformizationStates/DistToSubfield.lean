import Desingularization.LogResolution.UniformizationStates.PowOrthonormalBasis
open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.PthPowerSpan

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {p : ℕ} [hp : Fact p.Prime] [CharP M p]

lemma distToSubfield_nonneg (a : M) (E : Subfield M) : 0 ≤ distToSubfield a E :=
  le_ciInf fun _ => norm_nonneg _

lemma norm_sum_lt_one_of_forall_lt_one {T : Type} [Fintype T] (f : T → M) (h : ∀ t, ‖f t‖ < 1) : ‖∑ t, f t‖ < 1 := by
  rcases (Finset.univ : Finset T).eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty, norm_zero]; exact one_pos
  · obtain ⟨t, -, ht⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne f
    exact ht.trans_lt (h t)

lemma distToSubfield_pow_le_of_isPowOrthonormalBasis {k : ℕ} {T : Type} [Fintype T] {γ : T → M} {K1 : Subfield M}
    (hγ : IsPowOrthonormalBasis (p ^ k) γ K1) (ξ : M) (a : T → M) (ha : ξ = ∑ t, γ t * a t ^ p ^ k) (t : T) :
    distToSubfield (a t) K1 ^ p ^ k ≤ distToSubfield ξ K1 := by
  refine le_ciInf fun c => ?_
  obtain ⟨b, hb⟩ := hγ.span c
  have hbK := hγ.comp c c.2 b hb
  have e : ξ - c = ∑ t, γ t * (a - b) t ^ p ^ k := by
    rw [ha, hb, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Pi.sub_apply, sub_pow_char_pow]; ring
  have h := hγ.orth (a - b) t
  rw [← e, Pi.sub_apply] at h
  exact (pow_le_pow_left₀ (distToSubfield_nonneg _ _) (DistanceToSubfield.distToSubfield_le _ _ _ (hbK t)) _).trans h

lemma distToSubfield_lt_one_of_forall_lt_one {k : ℕ} {T : Type} [Fintype T] {γ : T → M} {K1 : Subfield M}
    (hγ : IsPowOrthonormalBasis (p ^ k) γ K1) (ξ : M) (a : T → M) (ha : ξ = ∑ t, γ t * a t ^ p ^ k)
    (h : ∀ t, distToSubfield (a t) K1 < 1) : distToSubfield ξ K1 < 1 := by
  have hne : Nonempty K1 := ⟨0⟩
  choose c hc using fun t => exists_lt_of_ciInf_lt (h t)
  have hmem : (∑ t, γ t * (c t : M) ^ p ^ k) ∈ K1 :=
    K1.sum_mem fun t _ => K1.mul_mem (hγ.mem t) (K1.pow_mem (c t).2 _)
  refine (DistanceToSubfield.distToSubfield_le _ _ _ hmem).trans_lt ?_
  have e : ξ - ∑ t, γ t * (c t : M) ^ p ^ k = ∑ t, γ t * (a t - c t) ^ p ^ k := by
    rw [ha, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [sub_pow_char_pow]; ring
  rw [e]
  refine norm_sum_lt_one_of_forall_lt_one _ fun t => ?_
  rw [norm_mul, norm_pow]
  calc ‖γ t‖ * ‖a t - c t‖ ^ p ^ k ≤ 1 * ‖a t - c t‖ ^ p ^ k :=
        mul_le_mul_of_nonneg_right (hγ.le1 t) (by positivity)
    _ < 1 := by
        rw [one_mul]
        exact pow_lt_one₀ (norm_nonneg _) (hc t) (pow_ne_zero _ hp.out.ne_zero)

noncomputable def shiftedRelationCoeff {T : Type} (γ : T → M) (k : ℕ) (f : ℕ → M) (t : T) (i : ℕ) : M :=
  if k ≤ i then f (i - k) * γ t ^ p ^ (i - k) else 0

lemma sum_shiftedRelationCoeff_mul_pow (k d : ℕ) {T : Type} [Fintype T] (γ : T → M) (a : T → M) (f : ℕ → M) :
    ∑ t, ∑ i ∈ Finset.range (k + d + 1), shiftedRelationCoeff (p := p) γ k f t i * a t ^ p ^ i =
      ∑ i ∈ Finset.range (d + 1), f i * (∑ t, γ t * a t ^ p ^ k) ^ p ^ i := by
  rw [Finset.sum_comm, add_assoc, Finset.sum_range_add]
  have h0 : ∑ i ∈ Finset.range k, ∑ t, shiftedRelationCoeff (p := p) γ k f t i * a t ^ p ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun t _ => ?_
    have : ¬ k ≤ i := by simpa using hi
    simp [shiftedRelationCoeff, this]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_pow_prime_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [shiftedRelationCoeff, Nat.le_add_right, if_true, Nat.add_sub_cancel_left]
  rw [mul_pow, ← pow_mul, ← pow_add]; ring

lemma sum_shiftedRelationCoeff_highest_mul_pow {k d : ℕ} {T : Type} [Fintype T] (γ : T → M) (a : T → M) (f : ℕ → M) :
    ∑ t, shiftedRelationCoeff (p := p) γ k f t (k + d) * a t ^ p ^ (k + d) =
      f d * (∑ t, γ t * a t ^ p ^ k) ^ p ^ d := by
  rw [sum_pow_prime_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [shiftedRelationCoeff, Nat.le_add_right, if_true, Nat.add_sub_cancel_left]
  rw [mul_pow, ← pow_mul, ← pow_add]; ring

end Desingularization.LogResolution.AlgClosedValuedFields.PthPowerSpan
