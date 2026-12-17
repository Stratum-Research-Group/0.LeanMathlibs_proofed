import Desingularization.SemistableReduction.TaylorPolydiscs.WeightedCoeffBound
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.NewtonIteration

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {R : Type u} [CommRing R]

lemma newtonIterate_succ (E : σ → MvPowerSeries σ R) (A B : Matrix σ σ R) (k : ℕ) :
    newtonIterate E A B (k + 1) = newtonStep E A B (newtonIterate E A B k) := rfl

lemma sum_smul_sum_smul_eq_of_mul_eq_one {A B : Matrix σ σ R} (hAB : A * B = 1) (Y : σ → MvPowerSeries σ R)
    (m : σ) : ∑ l, A m l • ∑ l', B l l' • Y l' = Y m := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have : ∀ l', ∑ l, A m l * B l l' = (A * B) m l' := fun l' => (Matrix.mul_apply).symm
  simp only [this, hAB, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

lemma subst_linear_add {τ : Type} {G : σ → MvPowerSeries τ R} (hG : ∀ i, VanishesBelowDegree 1 (G i))
    (c : σ → R) (f : MvPowerSeries σ R) :
    subst G (∑ l, c l • X l + f) = ∑ l, c l • G l + subst G f := by
  have hs := hasSubst_of_vanishesBelowDegree_one hG
  rw [← substAlgHom_apply hs, map_add, map_sum]
  simp only [map_smul, substAlgHom_apply, subst_X hs]

variable {E : σ → MvPowerSeries σ R} {A B : Matrix σ σ R}
  (hE0 : ∀ m, constantCoeff (E m) = 0) (hE1 : ∀ m l, coeff (Finsupp.single l 1) (E m) = A m l)
include hE0 hE1

lemma vanishesBelowDegree_one_formalInverse (m : σ) : VanishesBelowDegree 1 (formalInverse E A B m) := fun K hK => by
  rw [coeff_formalInverse_eq_coeff_newtonIterate]; exact vanishesBelowDegree_one_newtonIterate hE0 hE1 _ m K hK

lemma vanishesBelowDegree_formalInverse_sub_newtonIterate (j : ℕ) (m : σ) : VanishesBelowDegree (j + 1) (formalInverse E A B m - newtonIterate E A B (j + 1) m) := by
  intro K hK
  rw [map_sub, coeff_formalInverse_eq_coeff_newtonIterate, coeff_newtonIterate_eq_of_degree_lt hE0 hE1 K m (j + 1) (by omega), sub_self]

lemma vanishesBelowDegree_two_nonlinearPart (m : σ) : VanishesBelowDegree 2 (nonlinearPart E A m) := fun J hJ => by
  by_cases h0 : J = 0
  · subst h0; rw [coeff_zero_eq_constantCoeff_apply]; exact constantCoeff_nonlinearPart hE0 hE1 m
  · exact coeff_nonlinearPart_eq_zero_of_degree_lt_two hE0 hE1 m J h0 hJ

lemma coeff_single_formalInverse (m l : σ) : coeff (Finsupp.single l 1) (formalInverse E A B m) = B m l := by
  rw [coeff_formalInverse_eq_coeff_newtonIterate, Finsupp.degree_single, newtonIterate_succ]
  simp only [newtonStep, map_sum, coeff_smul, map_sub, coeff_X]
  have h2 : ∀ l', coeff (Finsupp.single l 1) (subst (newtonIterate E A B 1) (nonlinearPart E A l')) = 0 := fun l' =>
    vanishesBelowDegree_two_subst_nonlinearPart hE0 hE1 l' _ (vanishesBelowDegree_one_newtonIterate hE0 hE1 1) _ (by rw [Finsupp.degree_single]; norm_num)
  simp only [h2, sub_zero, Finsupp.single_left_inj one_ne_zero, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

lemma subst_formalInverse_eq_X (hAB : A * B = 1) (m : σ) : subst (formalInverse E A B) (E m) = X m := by
  have hG0 := vanishesBelowDegree_one_formalInverse (B := B) hE0 hE1
  ext K
  have h1 := vanishesBelowDegree_subst_sub (k := K.degree + 1) (m := 1) hG0 (vanishesBelowDegree_one_newtonIterate hE0 hE1 (K.degree + 1)) le_rfl
    (fun i => vanishesBelowDegree_formalInverse_sub_newtonIterate hE0 hE1 K.degree i) (E m)
    (fun J hJ hJ1 => absurd ((Finsupp.degree_eq_zero_iff J).1 (by omega)) hJ) K (by omega)
  rw [map_sub, sub_eq_zero] at h1
  rw [h1]
  have hE : E m = ∑ l, A m l • X l + nonlinearPart E A m := by simp [nonlinearPart]
  rw [hE, subst_linear_add (vanishesBelowDegree_one_newtonIterate hE0 hE1 (K.degree + 1))]
  have hX : X m = ∑ l, A m l • newtonIterate E A B (K.degree + 1 + 1) l +
      subst (newtonIterate E A B (K.degree + 1)) (nonlinearPart E A m) := by
    rw [newtonIterate_succ]
    simp only [newtonStep]
    rw [sum_smul_sum_smul_eq_of_mul_eq_one hAB (fun l' => X l' - subst (newtonIterate E A B (K.degree + 1)) (nonlinearPart E A l')) m]
    ring
  rw [hX, map_add, map_add, map_sum, map_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun l _ => ?_) rfl
  rw [coeff_smul, coeff_smul]
  have := vanishesBelowDegree_newtonIterate_sub_succ hE0 hE1 (B := B) K.degree l K (by omega)
  rw [map_sub, sub_eq_zero, show K.degree + 2 = K.degree + 1 + 1 from rfl] at this
  rw [this]

end

end Desingularization.SemistableReduction.UniversalPolydiscs.NewtonIteration
