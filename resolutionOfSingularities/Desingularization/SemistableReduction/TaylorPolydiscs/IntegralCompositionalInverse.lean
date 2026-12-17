import Desingularization.SemistableReduction.TaylorPolydiscs.NewtonIteration
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.NewtonIteration

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {K : Type u} [NormedField K] [IsUltrametricDist K]

lemma norm_det_le_one (M : Matrix σ σ K) (h : ∀ i j, ‖M i j‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun s _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, norm_mul]
  refine mul_le_one₀ (IsUltrametricDist.norm_intCast_le_one K _) (norm_nonneg _) ?_
  rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => h _ _)

lemma norm_inv_apply_le_inv_norm_det (M : Matrix σ σ K) (h : ∀ i j, ‖M i j‖ ≤ 1) (i j : σ) :
    ‖M⁻¹ i j‖ ≤ ‖M.det‖⁻¹ := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', norm_mul, norm_inv,
    Matrix.adjugate_apply]
  refine mul_le_of_le_one_right (inv_nonneg.2 (norm_nonneg _)) ?_
  refine norm_det_le_one _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp
  · exact h _ _

variable {E : σ → MvPowerSeries σ K} {A B : Matrix σ σ K}
  (hE0 : ∀ m, constantCoeff (E m) = 0) (hE1 : ∀ m l, coeff (Finsupp.single l 1) (E m) = A m l)
include hE0 hE1

lemma norm_coeff_nonlinearPart_le_one (hE : ∀ m I, ‖coeff I (E m)‖ ≤ 1) (m : σ) (I : σ →₀ ℕ) :
    ‖coeff I (nonlinearPart E A m)‖ ≤ 1 := by
  by_cases hI : I.degree < 2
  · rw [vanishesBelowDegree_two_nonlinearPart hE0 hE1 m I hI, norm_zero]; exact zero_le_one
  · have hX : ∀ l, coeff I (X l : MvPowerSeries σ K) = 0 := fun l => by
      rw [coeff_X, if_neg]
      rintro rfl; rw [Finsupp.degree_single] at hI; omega
    simp only [nonlinearPart, map_sub, map_sum, coeff_smul, hX, mul_zero, Finset.sum_const_zero, sub_zero]
    exact hE m I

lemma weightedCoeffBound_newtonIterate {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hE : ∀ m I, ‖coeff I (E m)‖ ≤ 1)
    (hB : ∀ m l, ‖B m l‖ ≤ γ⁻¹) : ∀ k m, WeightedCoeffBound γ γ (newtonIterate E A B k m)
  | 0, m => by simpa [newtonIterate] using weightedCoeffBound_zero (τ := σ) (K := K) (γ := γ) hγ.le
  | k + 1, m => by
    rw [newtonIterate_succ]
    simp only [newtonStep]
    refine weightedCoeffBound_sum hγ.le hγ.le _ _ fun l _ => ?_
    have h1 : WeightedCoeffBound γ (γ ^ 2) (X l - subst (newtonIterate E A B k) (nonlinearPart E A l)) :=
      (weightedCoeffBound_X hγ.le l).sub hγ.le (weightedCoeffBound_subst hγ.le hγ1 (vanishesBelowDegree_one_newtonIterate hE0 hE1 k) (weightedCoeffBound_newtonIterate hγ hγ1 hE hB k)
        (norm_coeff_nonlinearPart_le_one hE0 hE1 hE l) (vanishesBelowDegree_two_nonlinearPart hE0 hE1 l))
    refine (h1.smul (B m l)).mono ?_
    calc ‖B m l‖ * γ ^ 2 ≤ γ⁻¹ * γ ^ 2 := mul_le_mul_of_nonneg_right (hB m l) (by positivity)
      _ = γ := by field_simp

end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {K : Type u} [NormedField K] [IsUltrametricDist K]

theorem exists_integral_compositional_inverse (f : σ → MvPowerSeries σ K) (hint : ∀ m I, ‖coeff I (f m)‖ ≤ 1)
    (h0 : ∀ m, constantCoeff (f m) = 0) (hlin : Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin f ≠ 0) :
    ∃ s : σ → MvPowerSeries σ K, (∀ m, constantCoeff (s m) = 0 ∧ subst s (f m) = X m ∧
      subst f (s m) = X m) ∧
      ∀ m I, ‖coeff I (s m)‖ * ‖Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin f‖ ^ (2 * I.degree) ≤ ‖Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin f‖ := by
  let A : Matrix σ σ K := Matrix.of fun a b => coeff (Finsupp.single b 1) (f a)
  have hdet : Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin f = A.det := rfl
  have hAd : A.det ≠ 0 := hdet ▸ hlin
  have hAB : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 hAd)
  have hBA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 hAd)
  have hE1 : ∀ m l, coeff (Finsupp.single l 1) (f m) = A m l := fun m l => rfl
  have hAint : ∀ i j, ‖A i j‖ ≤ 1 := fun i j => hint i _
  have hs0 : ∀ m, constantCoeff (formalInverse f A A⁻¹ m) = 0 := fun m =>
    vanishesBelowDegree_one_iff.1 (vanishesBelowDegree_one_formalInverse (B := A⁻¹) h0 hE1 m)
  have hs1 : ∀ m l, coeff (Finsupp.single l 1) (formalInverse f A A⁻¹ m) = A⁻¹ m l := coeff_single_formalInverse h0 hE1
  have hleft : ∀ m, subst (formalInverse f A A⁻¹) (f m) = X m := subst_formalInverse_eq_X h0 hE1 hAB
  have ht : ∀ m, subst (formalInverse (formalInverse f A A⁻¹) A⁻¹ A) (formalInverse f A A⁻¹ m) = X m :=
    subst_formalInverse_eq_X hs0 hs1 hBA
  have hsub_s : HasSubst (formalInverse f A A⁻¹) := hasSubst_of_vanishesBelowDegree_one fun i => vanishesBelowDegree_one_iff.2 (hs0 i)
  have ht0 : ∀ m, constantCoeff (formalInverse (formalInverse f A A⁻¹) A⁻¹ A m) = 0 := fun m =>
    vanishesBelowDegree_one_iff.1 (vanishesBelowDegree_one_formalInverse (B := A) hs0 hs1 m)
  have hsub_t : HasSubst (formalInverse (formalInverse f A A⁻¹) A⁻¹ A) :=
    hasSubst_of_vanishesBelowDegree_one fun i => vanishesBelowDegree_one_iff.2 (ht0 i)
  have htf : formalInverse (formalInverse f A A⁻¹) A⁻¹ A = f := by
    funext m
    have := subst_comp_subst_apply hsub_s hsub_t (f m)
    rw [hleft m, subst_X hsub_t] at this
    rw [this]
    have hX : (fun i => subst (formalInverse (formalInverse f A A⁻¹) A⁻¹ A) (formalInverse f A A⁻¹ i)) =
        (X : σ → MvPowerSeries σ K) := funext ht
    rw [hX, subst_self]; rfl
  have hγ : 0 < ‖Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin f‖ := norm_pos_iff.2 hlin
  have hγ1 : ‖Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin f‖ ≤ 1 := hdet ▸ norm_det_le_one A hAint
  refine ⟨formalInverse f A A⁻¹, fun m => ⟨hs0 m, hleft m, ?_⟩, fun m I => ?_⟩
  · have := ht m
    rwa [htf] at this
  · have hB : ∀ m l, ‖A⁻¹ m l‖ ≤ ‖Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin f‖⁻¹ := fun m l => hdet ▸ norm_inv_apply_le_inv_norm_det A hAint m l
    rw [coeff_formalInverse_eq_coeff_newtonIterate]
    exact weightedCoeffBound_newtonIterate h0 hE1 hγ hγ1 hint hB _ m I

end

end Desingularization.SemistableReduction.UniversalPolydiscs.NewtonIteration
