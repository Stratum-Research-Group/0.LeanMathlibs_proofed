import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.SubstitutionWeight
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.NewtonInversion

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {R : Type u} [CommRing R]

lemma approx_succ (E : σ → MvPowerSeries σ R) (A B : Matrix σ σ R) (k : ℕ) :
    square E A B (k + 1) = chartMap E A B (square E A B k) := rfl

lemma matrix_linear_combination {A B : Matrix σ σ R} (hAB : A * B = 1) (Y : σ → MvPowerSeries σ R)
    (m : σ) : ∑ l, A m l • ∑ l', B l l' • Y l' = Y m := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have : ∀ l', ∑ l, A m l * B l l' = (A * B) m l' := fun l' => (Matrix.mul_apply).symm
  simp only [this, hAB, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

lemma subst_linear {τ : Type} {G : σ → MvPowerSeries τ R} (hG : ∀ i, Order 1 (G i))
    (c : σ → R) (f : MvPowerSeries σ R) :
    subst G (∑ l, c l • X l + f) = ∑ l, c l • G l + subst G f := by
  have hs := hasSubst_of_order hG
  rw [← substAlgHom_apply hs, map_add, map_sum]
  simp only [map_smul, substAlgHom_apply, subst_X hs]

variable {E : σ → MvPowerSeries σ R} {A B : Matrix σ σ R}
  (hE0 : ∀ m, constantCoeff (E m) = 0) (hE1 : ∀ m l, coeff (Finsupp.single l 1) (E m) = A m l)
include hE0 hE1

lemma inverse_order_eq_one (m : σ) : Order 1 (groupInvariant E A B m) := fun K hK => by
  rw [coeff_inverse]; exact approx_order hE0 hE1 _ m K hK

lemma order_inverse (j : ℕ) (m : σ) : Order (j + 1) (groupInvariant E A B m - square E A B (j + 1) m) := by
  intro K hK
  rw [map_sub, coeff_inverse, approx_stable hE0 hE1 K m (j + 1) (by omega), sub_self]

lemma two_le_order_nonlinearPart (m : σ) : Order 2 (normLevel E A m) := fun J hJ => by
  by_cases h0 : J = 0
  · subst h0; rw [coeff_zero_eq_constantCoeff_apply]; exact nonlinearPart_constantCoeff hE0 hE1 m
  · exact nonlinearPart_coeff hE0 hE1 m J h0 hJ

lemma inverse_linear (m l : σ) : coeff (Finsupp.single l 1) (groupInvariant E A B m) = B m l := by
  rw [coeff_inverse, Finsupp.degree_single, approx_succ]
  simp only [chartMap, map_sum, coeff_smul, map_sub, coeff_X]
  have h2 : ∀ l', coeff (Finsupp.single l 1) (subst (square E A B 1) (normLevel E A l')) = 0 := fun l' =>
    order_nonlinearPart hE0 hE1 l' _ (approx_order hE0 hE1 1) _ (by rw [Finsupp.degree_single]; norm_num)
  simp only [h2, sub_zero, Finsupp.single_left_inj one_ne_zero, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

lemma inverse_leftInverse (hAB : A * B = 1) (m : σ) : subst (groupInvariant E A B) (E m) = X m := by
  have hG0 := inverse_order_eq_one (B := B) hE0 hE1
  ext K
  have h1 := order_subst_sub (k := K.degree + 1) (m := 1) hG0 (approx_order hE0 hE1 (K.degree + 1)) le_rfl
    (fun i => order_inverse hE0 hE1 K.degree i) (E m)
    (fun J hJ hJ1 => absurd ((Finsupp.degree_eq_zero_iff J).1 (by omega)) hJ) K (by omega)
  rw [map_sub, sub_eq_zero] at h1
  rw [h1]
  have hE : E m = ∑ l, A m l • X l + normLevel E A m := by simp [normLevel]
  rw [hE, subst_linear (approx_order hE0 hE1 (K.degree + 1))]
  have hX : X m = ∑ l, A m l • square E A B (K.degree + 1 + 1) l +
      subst (square E A B (K.degree + 1)) (normLevel E A m) := by
    rw [approx_succ]
    simp only [chartMap]
    rw [matrix_linear_combination hAB (fun l' => X l' - subst (square E A B (K.degree + 1)) (normLevel E A l')) m]
    ring
  rw [hX, map_add, map_add, map_sum, map_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun l _ => ?_) rfl
  rw [coeff_smul, coeff_smul]
  have := approx_agree hE0 hE1 (B := B) K.degree l K (by omega)
  rw [map_sub, sub_eq_zero, show K.degree + 2 = K.degree + 1 + 1 from rfl] at this
  rw [this]

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.NewtonInversion
