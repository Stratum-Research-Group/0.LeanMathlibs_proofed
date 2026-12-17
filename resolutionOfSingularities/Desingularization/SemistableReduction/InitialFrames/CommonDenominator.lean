import Desingularization.SemistableReduction.InitialFrames.AlgebraicIndependenceOverClosure

universe u

namespace Desingularization.SemistableReduction.AffinoidFrames.SeparableRelations
open Polynomial

section
variable {P : Type u} [Field P]

theorem exists_eval_eq_sum_pow_lt_natDegree (F : Subfield P) (h q : P[X]) (hm : h.Monic) (hh : ∀ i, h.coeff i ∈ F)
    (hq : ∀ i, q.coeff i ∈ F) (t : P) (ht : h.eval t = 0) :
    ∃ e : Fin h.natDegree → P, (∀ r, e r ∈ F) ∧ q.eval t = ∑ r, e r * t ^ (r : ℕ) := by
  replace hh : ∀ i, h.coeff i ∈ Set.range (algebraMap F P) := fun i => by
    rw [range_algebraMap_subfield]; exact hh i
  replace hq : ∀ i, q.coeff i ∈ Set.range (algebraMap F P) := fun i => by
    rw [range_algebraMap_subfield]; exact hq i
  obtain ⟨hF, hFm, -, hFmon⟩ := lifts_and_degree_eq_and_monic ((lifts_iff_coeff_lifts h).2 hh) hm
  obtain ⟨qF, rfl⟩ := exists_map_eq_of_coeff_mem_range q hq
  have hFt : aeval t hF = 0 := by rw [aeval_def, eval₂_eq_eval_map, hFm, ht]
  have hF1 : hF ≠ 1 := by
    rintro rfl; simp at hFt
  have hdeg : (qF %ₘ hF).natDegree < hF.natDegree := natDegree_modByMonic_lt qF hFmon hF1
  have hnd : hF.natDegree = h.natDegree := by rw [← hFm, hFmon.natDegree_map]
  refine ⟨fun r => ((qF %ₘ hF).coeff r : P), fun r => ((qF %ₘ hF).coeff r).2, ?_⟩
  have h1 : (qF.map (algebraMap F P)).eval t = aeval t (qF %ₘ hF) := by
    rw [aeval_modByMonic_eq_self_of_root hFt, aeval_def, eval₂_eq_eval_map]
  rw [h1, aeval_eq_sum_range' (hnd ▸ hdeg), Finset.sum_range]
  rfl

theorem exists_mul_aeval_eq_aeval_of_mem_adjoin {E : Type*} [Field E] [Algebra E P] {m : ℕ} (y : Fin m → P) {x : P}
    (hx : x ∈ IntermediateField.adjoin E (Set.range y)) :
    ∃ U W : MvPolynomial (Fin m) E, MvPolynomial.aeval y W ≠ 0 ∧
      x * MvPolynomial.aeval y W = MvPolynomial.aeval y U := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact ⟨MvPolynomial.X l, 1, by simp, by simp⟩
  | algebraMap e => exact ⟨MvPolynomial.C e, 1, by simp, by simp⟩
  | add x y' _ _ h1 h2 =>
    obtain ⟨U1, W1, hW1, e1⟩ := h1
    obtain ⟨U2, W2, hW2, e2⟩ := h2
    refine ⟨U1 * W2 + U2 * W1, W1 * W2, by simp [hW1, hW2], ?_⟩
    simp only [map_add, map_mul]
    rw [← e1, ← e2]; ring
  | mul x y' _ _ h1 h2 =>
    obtain ⟨U1, W1, hW1, e1⟩ := h1
    obtain ⟨U2, W2, hW2, e2⟩ := h2
    refine ⟨U1 * U2, W1 * W2, by simp [hW1, hW2], ?_⟩
    simp only [map_mul]
    rw [← e1, ← e2]; ring
  | inv x _ h1 =>
    obtain ⟨U1, W1, hW1, e1⟩ := h1
    by_cases hx0 : x = 0
    · exact ⟨0, 1, by simp, by simp [hx0]⟩
    · refine ⟨W1, U1, ?_, ?_⟩
      · rw [← e1]; exact mul_ne_zero hx0 hW1
      · rw [← e1]; field_simp

theorem exists_common_denominator_of_mem_adjoin {E : Type*} [Field E] [Algebra E P] {m : ℕ} (y : Fin m → P) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (x : ι → P)
    (hx : ∀ i, x i ∈ IntermediateField.adjoin E (Set.range y)) :
    ∃ (U : ι → MvPolynomial (Fin m) E) (W : MvPolynomial (Fin m) E), MvPolynomial.aeval y W ≠ 0 ∧
      ∀ i, x i * MvPolynomial.aeval y W = MvPolynomial.aeval y (U i) := by
  choose U W hW e using fun i => exists_mul_aeval_eq_aeval_of_mem_adjoin y (hx i)
  refine ⟨fun i => U i * ∏ j ∈ Finset.univ.erase i, W j, ∏ j, W j, ?_, ?_⟩
  · rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun j _ => hW j
  · intro i
    rw [← Finset.mul_prod_erase Finset.univ W (Finset.mem_univ i)]
    simp only [map_mul, map_prod]
    rw [← mul_assoc, e i]

end
end Desingularization.SemistableReduction.AffinoidFrames.SeparableRelations
