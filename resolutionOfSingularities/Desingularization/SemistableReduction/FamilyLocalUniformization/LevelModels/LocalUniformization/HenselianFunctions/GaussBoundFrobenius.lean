import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.UltrametricEvalEstimates
open MvPolynomial
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F]
variable {R : Type*} [CommRing R] (ι : R →+* F)

theorem sum_mul_sum_eq_of_mul_eq_one {e : ℕ} (M N : Matrix (Fin e) (Fin e) R) (hMulEqOne : N * M = 1) (x : Fin e → F) :
    (fun i => ∑ j, ι (N i j) * ∑ l, ι (M j l) * x l) = x := by
  funext i
  have h1 : ∀ l, ∑ j, ι (N i j) * ι (M j l) = if i = l then 1 else 0 := fun l => by
    have := congrFun (congrFun hMulEqOne i) l
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simp_rw [← map_mul, ← map_sum, this]
    split_ifs <;> simp
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, h1]
  simp

theorem gaussBound_of_matrix_mul_eq_add_small {e : ℕ} {y z δ : Fin e → F} {r : ℝ} (hr : 0 < r) (hy : ∀ i, ‖y i‖ = r)
    (hδ : ∀ i, ‖δ i‖ < r)
    (hG : ∀ (P : MvPolynomial (Fin e) R) d, ‖ι (P.coeff d)‖ * ∏ i, r ^ d i ≤ ‖eval₂ ι y P‖)
    (M N : Matrix (Fin e) (Fin e) R) (hMulEqOne : N * M = 1) (hM : ∀ i j, ‖ι (M i j)‖ ≤ 1)
    (hz : ∀ i, ∑ j, ι (M i j) * z j = y i + δ i) (P : MvPolynomial (Fin e) R) (d : Fin e →₀ ℕ) :
    ‖ι (P.coeff d)‖ * ∏ i, r ^ d i ≤ ‖eval₂ ι z P‖ := by
  set H := bind₁ (fun i => ∑ j, C (N i j) * X j) P with hH
  have hev : ∀ x : Fin e → F, eval₂ ι x H = eval₂ ι (fun i => ∑ j, ι (N i j) * x j) P := by
    intro x
    have := eval₂Hom_bind₁ ι x (fun i => ∑ j, C (N i j) * X j) P
    simp only [coe_eval₂Hom] at this
    rw [hH, this]
    congr 1; funext i
    simp [eval₂_sum]
  have hz' : (fun i => ∑ j, ι (N i j) * (y + δ) j) = z := by
    conv_rhs => rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.sum_mul_sum_eq_of_mul_eq_one ι M N hMulEqOne z]
    funext i
    simp only [hz, Pi.add_apply]
  have h1 : eval₂ ι z P = eval₂ ι (y + δ) H := by rw [hev, hz']
  have h2 : eval₂ ι y P = eval₂ ι (fun j => ∑ l, ι (M j l) * y l) H := by
    rw [hev, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.sum_mul_sum_eq_of_mul_eq_one ι M N hMulEqOne y]
  have hMy : ∀ j, ‖∑ l, ι (M j l) * y l‖ ≤ r := fun j =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr.le fun l _ => by
      rw [norm_mul, hy]
      calc ‖ι (M j l)‖ * r ≤ 1 * r := mul_le_mul_of_nonneg_right (hM j l) hr.le
        _ = r := one_mul r
  have h3 : ‖eval₂ ι (fun j => ∑ l, ι (M j l) * y l) H‖ ≤ ‖eval₂ ι y H‖ :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.norm_eval₂_le_of_forall_coeff_le ι hr.le hMy H (norm_nonneg _) (hG H)
  have h4 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.norm_eval₂_add_eq_of_norm_lt_radius ι hr hy hδ H (hG H)
  calc ‖ι (P.coeff d)‖ * ∏ i, r ^ d i ≤ ‖eval₂ ι y P‖ := hG P d
    _ = ‖eval₂ ι (fun j => ∑ l, ι (M j l) * y l) H‖ := by rw [h2]
    _ ≤ ‖eval₂ ι y H‖ := h3
    _ = ‖eval₂ ι (y + δ) H‖ := h4.symm
    _ = ‖eval₂ ι z P‖ := by rw [h1]

theorem gaussBound_of_gaussBound_pow_of_frobenius {e q : ℕ} (hq : q ≠ 0) {s : Fin e → F} {r : ℝ} (hr : 0 ≤ r) (φR : R →+* R) (Φ : F →+* F)
    (hΦ : ∀ x, Φ x = x ^ q) (hc : ∀ c, ι (φR c) = Φ (ι c))
    (hG : ∀ (P : MvPolynomial (Fin e) R) d,
      ‖ι (P.coeff d)‖ * ∏ i, (r ^ q) ^ d i ≤ ‖eval₂ ι (fun i => s i ^ q) P‖)
    (P : MvPolynomial (Fin e) R) (d : Fin e →₀ ℕ) : ‖ι (P.coeff d)‖ * ∏ i, r ^ d i ≤ ‖eval₂ ι s P‖ := by
  have h := hG (map φR P) d
  rw [coeff_map, hc, hΦ, eval₂_map] at h
  have e1 : ι.comp φR = Φ.comp ι := RingHom.ext hc
  have e2 : eval₂ (Φ.comp ι) (fun i => s i ^ q) P = Φ (eval₂ ι s P) := by
    rw [eval₂_comp_left]; congr 1; funext i; exact (hΦ _).symm
  rw [e1, e2, hΦ, norm_pow, norm_pow] at h
  have e3 : ∏ i, (r ^ q) ^ d i = (∏ i, r ^ d i) ^ q := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, ← pow_mul, mul_comm]
  rw [e3, ← mul_pow] at h
  exact (pow_le_pow_iff_left₀ (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ => pow_nonneg hr _))
    (norm_nonneg _) hq).1 h

theorem gaussBound_pow_of_gaussBound {e q : ℕ} (hq : q ≠ 0) {s : Fin e → F} {r : ℝ}
    (hG : ∀ (P : MvPolynomial (Fin e) R) d, ‖ι (P.coeff d)‖ * ∏ i, r ^ d i ≤ ‖eval₂ ι s P‖)
    (P : MvPolynomial (Fin e) R) (d : Fin e →₀ ℕ) :
    ‖ι (P.coeff d)‖ * ∏ i, (r ^ q) ^ d i ≤ ‖eval₂ ι (fun i => s i ^ q) P‖ := by
  have h := hG (expand q P) (q • d)
  rw [coeff_expand_smul q hq, eval₂_expand, show (s ^ q) = (fun i => s i ^ q) from rfl] at h
  convert h using 2
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul, ← pow_mul, mul_comm]

end

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F]

theorem norm_det_le_one {e : ℕ} (A : Matrix (Fin e) (Fin e) F) (hA : ∀ i j, ‖A i j‖ ≤ 1) : ‖A.det‖ ≤ 1 := by
  rw [Matrix.det_apply']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => ?_
  rw [norm_mul, norm_prod]
  have hs : ‖((Equiv.Perm.sign σ : ℤ) : F)‖ ≤ 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp
  calc ‖((Equiv.Perm.sign σ : ℤ) : F)‖ * ∏ i, ‖A (σ i) i‖ ≤ 1 * 1 :=
        mul_le_mul hs (Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => hA _ _)
          (Finset.prod_nonneg fun i _ => norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem norm_adjugate_apply_le_one {e : ℕ} (A : Matrix (Fin e) (Fin e) F) (hA : ∀ i j, ‖A i j‖ ≤ 1) (i j : Fin e) :
    ‖A.adjugate i j‖ ≤ 1 := by
  classical
  rw [Matrix.adjugate_apply]
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.norm_det_le_one _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp
  · exact hA a b

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound
