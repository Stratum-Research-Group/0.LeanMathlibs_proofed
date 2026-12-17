import Desingularization.SemistableReduction.TaylorPolydiscs.CoeffsNormLeOne
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.OrthonormalPowerBasis

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.TaylorMap

variable {E : Type u} [NormedField E] [IsUltrametricDist E] {σ : Type} [Fintype σ] [DecidableEq σ]
variable {p : ℕ} [hp : Fact p.Prime] [CharP E p]
variable (u : σ → E) (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u)

lemma sum_basisMonomial_mul_levelComponents_pow (N : ℕ) (x : E) :
    x = ∑ I, basisMonomial u (fun m => (I m : ℕ)) * levelComponents u hu N x I ^ p ^ (N + 1) := sum_boxBasis_mul_levelComponents_pow u hu N x

lemma mk_taylorPolynomial_mul (N : ℕ) (x y : E) :
    Ideal.Quotient.mk (powIdeal σ E (p ^ (N + 1))) (taylorPolynomial u hu N (x * y)) =
      Ideal.Quotient.mk (powIdeal σ E (p ^ (N + 1))) (taylorPolynomial u hu N x * taylorPolynomial u hu N y) := by
  rw [mk_taylorPolynomial_eq_of_decomposition u hu N (x * y)
    (fun II : (σ → Fin (p ^ (N + 1))) × (σ → Fin (p ^ (N + 1))) => fun m => (II.1 m : ℕ) + II.2 m)
    (fun II => levelComponents u hu N x II.1 * levelComponents u hu N y II.2)]
  · congr 1
    simp only [taylorPolynomial, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun I' _ => ?_
    rw [show (fun m => (I m : ℕ) + I' m) = (fun m => (I m : ℕ)) + (fun m => (I' m : ℕ)) from rfl,
      shiftedMonomial_add, mul_pow, map_mul]
    ring
  · conv_lhs => rw [sum_basisMonomial_mul_levelComponents_pow u hu N x, sum_basisMonomial_mul_levelComponents_pow u hu N y]
    simp only [Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun I' _ => ?_
    rw [show (fun m => (I m : ℕ) + I' m) = (fun m => (I m : ℕ)) + (fun m => (I' m : ℕ)) from rfl,
      basisMonomial_add, mul_pow]
    ring

lemma mk_taylorPolynomial_add (N : ℕ) (x y : E) :
    Ideal.Quotient.mk (powIdeal σ E (p ^ (N + 1))) (taylorPolynomial u hu N (x + y)) =
      Ideal.Quotient.mk (powIdeal σ E (p ^ (N + 1))) (taylorPolynomial u hu N x + taylorPolynomial u hu N y) := by
  rw [mk_taylorPolynomial_eq_of_decomposition u hu N (x + y) (fun I : σ → Fin (p ^ (N + 1)) => fun m => (I m : ℕ))
    (fun I => levelComponents u hu N x I + levelComponents u hu N y I)]
  · congr 1
    simp only [taylorPolynomial, add_pow_char_pow, map_add, mul_add, Finset.sum_add_distrib]
  · conv_lhs => rw [sum_basisMonomial_mul_levelComponents_pow u hu N x, sum_basisMonomial_mul_levelComponents_pow u hu N y]
    simp only [add_pow_char_pow, mul_add, Finset.sum_add_distrib]

lemma mk_taylorPolynomial_one (N : ℕ) :
    Ideal.Quotient.mk (powIdeal σ E (p ^ (N + 1))) (taylorPolynomial u hu N 1) =
      Ideal.Quotient.mk (powIdeal σ E (p ^ (N + 1))) 1 := by
  rw [mk_taylorPolynomial_eq_of_decomposition u hu N 1 (fun _ : Unit => (0 : σ → ℕ)) (fun _ => 1) (by simp [basisMonomial])]
  simp [shiftedMonomial]

lemma mk_taylorPolynomial_apply_basis (N : ℕ) (m : σ) :
    Ideal.Quotient.mk (powIdeal σ E (p ^ (N + 1))) (taylorPolynomial u hu N (u m)) =
      Ideal.Quotient.mk (powIdeal σ E (p ^ (N + 1))) (C (u m) + X m) := by
  rw [mk_taylorPolynomial_eq_of_decomposition u hu N (u m) (fun _ : Unit => Pi.single m 1) (fun _ => 1)
    (by simp [basisMonomial, Pi.single_apply])]
  simp [shiftedMonomial, Pi.single_apply]

lemma lt_pow_degree_succ_of_mem_antidiagonal {J J1 J2 : σ →₀ ℕ} (h : (J1, J2) ∈ Finset.HasAntidiagonal.antidiagonal J) :
    (∀ m, J1 m < p ^ (J.degree + 1)) ∧ ∀ m, J2 m < p ^ (J.degree + 1) := by
  have h' := Finset.HasAntidiagonal.mem_antidiagonal.1 h
  refine ⟨fun m => lt_of_le_of_lt ?_ (lt_pow_degree_succ J m), fun m => lt_of_le_of_lt ?_ (lt_pow_degree_succ J m)⟩ <;>
    rw [← h'] <;> simp

noncomputable def taylorRingHom : E →+* MvPowerSeries σ E where
  toFun := taylorFun u hu
  map_one' := by
    ext J
    rw [coeff_taylorFun u hu 1 J J.degree (lt_pow_degree_succ J), coeff_eq_of_mk_powIdeal_eq (mk_taylorPolynomial_one u hu _) J (lt_pow_degree_succ J)]
  map_mul' x y := by
    ext J
    rw [coeff_taylorFun u hu _ J J.degree (lt_pow_degree_succ J), coeff_eq_of_mk_powIdeal_eq (mk_taylorPolynomial_mul u hu _ x y) J (lt_pow_degree_succ J),
      coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun ⟨J1, J2⟩ h => ?_
    dsimp only
    rw [coeff_taylorFun u hu x J1 J.degree (lt_pow_degree_succ_of_mem_antidiagonal h).1, coeff_taylorFun u hu y J2 J.degree (lt_pow_degree_succ_of_mem_antidiagonal h).2]
  map_zero' := by
    ext J
    have h := coeff_eq_of_mk_powIdeal_eq (mk_taylorPolynomial_add u hu J.degree 0 0) J (lt_pow_degree_succ J)
    rw [add_zero, map_add] at h
    rw [coeff_taylorFun u hu 0 J J.degree (lt_pow_degree_succ J), map_zero]
    linear_combination -h
  map_add' x y := by
    ext J
    rw [map_add, coeff_taylorFun u hu _ J J.degree (lt_pow_degree_succ J), coeff_taylorFun u hu x J J.degree (lt_pow_degree_succ J),
      coeff_taylorFun u hu y J J.degree (lt_pow_degree_succ J), coeff_eq_of_mk_powIdeal_eq (mk_taylorPolynomial_add u hu _ x y) J (lt_pow_degree_succ J),
      map_add]

lemma taylorRingHom_apply (x : E) : taylorRingHom u hu x = taylorFun u hu x := rfl

end Desingularization.SemistableReduction.UniversalPolydiscs.TaylorMap
