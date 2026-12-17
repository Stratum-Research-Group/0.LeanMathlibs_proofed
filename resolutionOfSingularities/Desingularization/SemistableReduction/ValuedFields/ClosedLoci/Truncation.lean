import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.TaylorPolynomial
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.OrthonormalReduction

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.TaylorExpansionUniqueness

variable {E : Type u} [NormedField E] [IsUltrametricDist E] {σ : Type} [Fintype σ] [DecidableEq σ]
variable {p : ℕ} [hp : Fact p.Prime] [CharP E p]
variable (u : σ → E) (hu : IsOrthogonalBasis p u)

lemma decomposition_unique (N : ℕ) (x : E) :
    x = ∑ I, monomial u (fun m => (I m : ℕ)) * decomposition u hu N x I ^ p ^ (N + 1) := decomposition_spec u hu N x

lemma translate_mul (N : ℕ) (x y : E) :
    Ideal.Quotient.mk (coeffAt σ E (p ^ (N + 1))) (tau u hu N (x * y)) =
      Ideal.Quotient.mk (coeffAt σ E (p ^ (N + 1))) (tau u hu N x * tau u hu N y) := by
  rw [taylorExpansion_unique u hu N (x * y)
    (fun II : (σ → Fin (p ^ (N + 1))) × (σ → Fin (p ^ (N + 1))) => fun m => (II.1 m : ℕ) + II.2 m)
    (fun II => decomposition u hu N x II.1 * decomposition u hu N y II.2)]
  · congr 1
    simp only [tau, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun I' _ => ?_
    rw [show (fun m => (I m : ℕ) + I' m) = (fun m => (I m : ℕ)) + (fun m => (I' m : ℕ)) from rfl,
      series_add, mul_pow, map_mul]
    ring
  · conv_lhs => rw [decomposition_unique u hu N x, decomposition_unique u hu N y]
    simp only [Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun I' _ => ?_
    rw [show (fun m => (I m : ℕ) + I' m) = (fun m => (I m : ℕ)) + (fun m => (I' m : ℕ)) from rfl,
      monomial_add, mul_pow]
    ring

lemma translate_add (N : ℕ) (x y : E) :
    Ideal.Quotient.mk (coeffAt σ E (p ^ (N + 1))) (tau u hu N (x + y)) =
      Ideal.Quotient.mk (coeffAt σ E (p ^ (N + 1))) (tau u hu N x + tau u hu N y) := by
  rw [taylorExpansion_unique u hu N (x + y) (fun I : σ → Fin (p ^ (N + 1)) => fun m => (I m : ℕ))
    (fun I => decomposition u hu N x I + decomposition u hu N y I)]
  · congr 1
    simp only [tau, add_pow_char_pow, map_add, mul_add, Finset.sum_add_distrib]
  · conv_lhs => rw [decomposition_unique u hu N x, decomposition_unique u hu N y]
    simp only [add_pow_char_pow, mul_add, Finset.sum_add_distrib]

lemma translate_one (N : ℕ) :
    Ideal.Quotient.mk (coeffAt σ E (p ^ (N + 1))) (tau u hu N 1) =
      Ideal.Quotient.mk (coeffAt σ E (p ^ (N + 1))) 1 := by
  rw [taylorExpansion_unique u hu N 1 (fun _ : Unit => (0 : σ → ℕ)) (fun _ => 1) (by simp [monomial])]
  simp [PowerIndex]

lemma translate_unit (N : ℕ) (m : σ) :
    Ideal.Quotient.mk (coeffAt σ E (p ^ (N + 1))) (tau u hu N (u m)) =
      Ideal.Quotient.mk (coeffAt σ E (p ^ (N + 1))) (C (u m) + X m) := by
  rw [taylorExpansion_unique u hu N (u m) (fun _ : Unit => Pi.single m 1) (fun _ => 1)
    (by simp [monomial, Pi.single_apply])]
  simp [PowerIndex, Pi.single_apply]

lemma level_le {J J1 J2 : σ →₀ ℕ} (h : (J1, J2) ∈ Finset.HasAntidiagonal.antidiagonal J) :
    (∀ m, J1 m < p ^ (J.degree + 1)) ∧ ∀ m, J2 m < p ^ (J.degree + 1) := by
  have h' := Finset.HasAntidiagonal.mem_antidiagonal.1 h
  refine ⟨fun m => lt_of_le_of_lt ?_ (level_lt J m), fun m => lt_of_le_of_lt ?_ (level_lt J m)⟩ <;>
    rw [← h'] <;> simp

noncomputable def truncation : E →+* MvPowerSeries σ E where
  toFun := taylorPolynomial u hu
  map_one' := by
    ext J
    rw [coeff_taylor u hu 1 J J.degree (level_lt J), coeff_eq_of_mk (translate_one u hu _) J (level_lt J)]
  map_mul' x y := by
    ext J
    rw [coeff_taylor u hu _ J J.degree (level_lt J), coeff_eq_of_mk (translate_mul u hu _ x y) J (level_lt J),
      coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun ⟨J1, J2⟩ h => ?_
    dsimp only
    rw [coeff_taylor u hu x J1 J.degree (level_le h).1, coeff_taylor u hu y J2 J.degree (level_le h).2]
  map_zero' := by
    ext J
    have h := coeff_eq_of_mk (translate_add u hu J.degree 0 0) J (level_lt J)
    rw [add_zero, map_add] at h
    rw [coeff_taylor u hu 0 J J.degree (level_lt J), map_zero]
    linear_combination -h
  map_add' x y := by
    ext J
    rw [map_add, coeff_taylor u hu _ J J.degree (level_lt J), coeff_taylor u hu x J J.degree (level_lt J),
      coeff_taylor u hu y J J.degree (level_lt J), coeff_eq_of_mk (translate_add u hu _ x y) J (level_lt J),
      map_add]

lemma truncation_apply (x : E) : truncation u hu x = taylorPolynomial u hu x := rfl

end Desingularization.SemistableReduction.RegularModels.HullDynamics.TaylorExpansionUniqueness
