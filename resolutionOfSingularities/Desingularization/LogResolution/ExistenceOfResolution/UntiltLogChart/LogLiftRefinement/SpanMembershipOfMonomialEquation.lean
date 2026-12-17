import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.Flatness
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.SpanMembershipOfMonomialEquation
section

open MvPolynomial

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.mem_span_C_X_of_prod_X_pow_mul_eq {n : ℕ} (p : ℕ) [Fact p.Prime] (l : Fin n) (δ : Fin n → ℕ) (hδ : δ l = 0)
    (a b1 b2 : MvPolynomial (Fin n) ℤ)
    (h : (∏ j, X j ^ δ j) * a = C (p : ℤ) * b1 + X l * b2) :
    a ∈ Ideal.span {C (p : ℤ), (X l : MvPolynomial (Fin n) ℤ)} := by
  let q : MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) (ZMod p) := map (Int.castRingHom (ZMod p))
  have hqp : q (C (p : ℤ)) = 0 := by
    simp only [q, map_C]; simp
  have h1 : (X l : MvPolynomial (Fin n) (ZMod p)) ∣ (∏ j, X j ^ δ j) * q a := by
    have := congrArg q h
    simp only [map_mul, map_add, hqp, zero_mul, zero_add, map_prod, map_pow, q, map_X] at this
    exact ⟨_, this⟩
  have hnd : ¬ (X l : MvPolynomial (Fin n) (ZMod p)) ∣ ∏ j, X j ^ δ j := by
    rintro ⟨d, hd⟩
    have := congrArg (eval (fun j => if j = l then (0 : ZMod p) else 1)) hd
    simp only [map_prod, map_pow, eval_X, map_mul, if_true, zero_mul] at this
    rw [Finset.prod_eq_one] at this
    · exact one_ne_zero this
    · intro j _
      by_cases hj : j = l
      · subst hj; rw [hδ, pow_zero]
      · rw [if_neg hj, one_pow]
  obtain ⟨e, he⟩ := (X_dvd_mul_iff.1 h1).resolve_left hnd
  obtain ⟨e', rfl⟩ := map_surjective (Int.castRingHom (ZMod p)) (ZMod.intCast_surjective) e
  have hdiv : C (p : ℤ) ∣ a - X l * e' := by
    rw [C_dvd_iff_map_hom_eq_zero (Int.castRingHom (ZMod p)) (p : ℤ)
      (fun r => by rw [eq_intCast]; exact ZMod.intCast_zmod_eq_zero_iff_dvd r p)]
    rw [map_sub, map_mul, map_X]
    show q a - _ = 0
    rw [he, sub_self]
  obtain ⟨d, hd⟩ := hdiv
  rw [Ideal.mem_span_pair]
  exact ⟨d, e', by rw [mul_comm d, ← hd, mul_comm e']; ring⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.mem_span_pair_of_algebraMap_mul_eq {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    (c x1 x2 : R) (hc : ∀ a b1 b2 : R, c * a = x1 * b1 + x2 * b2 → a ∈ Ideal.span {x1, x2}) {y z1 z2 : S}
    (h : algebraMap R S c * y = algebraMap R S x1 * z1 + algebraMap R S x2 * z2) :
    y ∈ Ideal.span {algebraMap R S x1, algebraMap R S x2} := by
  let f : Fin 3 → R := ![c, -x1, -x2]
  let w : Fin 3 → S := ![y, z1, z2]
  have hsum : ∑ i, f i • w i = 0 := by
    simp only [Fin.sum_univ_three, f, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Algebra.smul_def, map_neg, neg_mul, h]
    ring
  obtain ⟨k, a, y', hx, hz⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := R) (M := S)
    (f := f) (x := w) (by convert hsum using 0)
  have hy : y = ∑ j, a 0 j • y' j := hx 0
  rw [hy]
  refine Ideal.sum_mem _ (fun j _ => ?_)
  have h0 := hz j
  simp only [Fin.sum_univ_three, f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, neg_mul] at h0
  have ha : a 0 j ∈ Ideal.span {x1, x2} := hc (a 0 j) (a 1 j) (a 2 j) (by linear_combination h0)
  have hm : algebraMap R S (a 0 j) ∈ Ideal.map (algebraMap R S) (Ideal.span {x1, x2}) :=
    Ideal.mem_map_of_mem _ ha
  rw [Ideal.map_span, Set.image_pair] at hm
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_right _ _ hm

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.SpanMembershipOfMonomialEquation
