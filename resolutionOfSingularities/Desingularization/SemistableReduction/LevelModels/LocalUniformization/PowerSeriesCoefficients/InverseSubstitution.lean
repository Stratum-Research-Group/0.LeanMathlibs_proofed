import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LinearSubstitution
open MvPowerSeries Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.VanishesBelowDegree

section
variable {K : Type*} [Field K]

theorem exists_inverse_matrix_mem_of_det_inv_mem {σ : Type*} [Fintype σ] [DecidableEq σ] (R : Subring K) (M : Matrix σ σ K)
    (hM : ∀ i j, M i j ∈ R) (hdet : M.det ∈ R ∧ M.det ≠ 0 ∧ M.det⁻¹ ∈ R) :
    ∃ P : Matrix σ σ K, (∀ i j, P i j ∈ R) ∧ P * M = 1 ∧ M * P = 1 := by
  let MR : Matrix σ σ R := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have hmap : MR.map R.subtype = M := by ext i j; rfl
  have hdetR : R.subtype MR.det = M.det := by
    rw [RingHom.map_det]; exact congrArg Matrix.det hmap
  have hunit : IsUnit MR.det := by
    refine isUnit_iff_exists_inv.2 ⟨⟨M.det⁻¹, hdet.2.2⟩, ?_⟩
    apply Subtype.ext
    show R.subtype MR.det * M.det⁻¹ = 1
    rw [hdetR, mul_inv_cancel₀ hdet.2.1]
  refine ⟨MR⁻¹.map R.subtype, fun i j => (MR⁻¹ i j).2, ?_, ?_⟩
  · rw [← hmap, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ hunit, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [← hmap, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hunit, Matrix.map_one _ (map_zero _) (map_one _)]

theorem exists_subst_leftInverse_of_det_inv_mem {σ σ' : Type*} [Fintype σ] [DecidableEq σ] [Finite σ'] (R : Subring K)
    (c : σ → MvPowerSeries σ' K) (a : σ → σ') (hc : ∀ i, c i ∈ coeffSubring R σ')
    (hc0 : ∀ i, constantCoeff (c i) = 0)
    (hdet : (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (c i)).det ∈ R ∧
      (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (c i)).det ≠ 0 ∧
      (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (c i)).det⁻¹ ∈ R) :
    ∃ c' : σ' → MvPowerSeries σ K, (∀ j, c' j ∈ coeffSubring R σ) ∧ (∀ j, constantCoeff (c' j) = 0) ∧
      ∀ F, subst c' (subst c F) = F := by
  classical
  have : Fintype σ' := Fintype.ofFinite σ'
  set M : Matrix σ σ K := Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (c i) with hMdef
  have ha : Function.Injective a := by
    intro l l' hll'
    by_contra hne
    apply hdet.2.1
    exact Matrix.det_zero_of_column_eq hne fun i => by simp [M, hll']
  obtain ⟨P, hPR, hPM, hMP⟩ := exists_inverse_matrix_mem_of_det_inv_mem R M (fun i l => (hc i) _) hdet
  let ρ : σ' → MvPowerSeries σ K := fun j => ∑ l, if a l = j then X l else 0
  have hρa : ∀ l, ρ (a l) = X l := fun l => by
    simp only [ρ, ha.eq_iff]; simp
  have hρ0 : ∀ j, constantCoeff (ρ j) = 0 := fun j => by simp [ρ, apply_ite]
  have hρR : ∀ j, ρ j ∈ coeffSubring R σ := fun j =>
    Subring.sum_mem _ fun l _ => by split_ifs; exacts [X_mem_coeffSubring R l, Subring.zero_mem _]
  have hρ1 : ∀ j m, coeff (Finsupp.single m 1) (ρ j) = if a m = j then 1 else 0 := by
    intro j m
    simp only [ρ, map_sum]
    rw [Finset.sum_eq_single m]
    · split_ifs <;> simp [coeff_X]
    · intro l _ hlm
      split_ifs
      · rw [coeff_X, if_neg]; intro h; exact hlm (Finsupp.single_left_injective one_ne_zero h).symm
      · simp
    · simp
  have hρs : HasSubst ρ := hasSubst_of_constantCoeff_zero hρ0
  let g : σ → MvPowerSeries σ K := fun i => subst ρ (c i)
  have hgR : ∀ i, g i ∈ coeffSubring R σ := fun i => subst_mem_coeffSubring R hρs hρR (hc i)
  have hg0 : ∀ i, constantCoeff (g i) = 0 := fun i => constantCoeff_subst_eq_zero hρs hρ0 (hc0 i)
  have hg1 : ∀ i m, coeff (Finsupp.single m 1) (g i) = M i m := by
    intro i m
    simp only [g]
    rw [coeff_single_one_subst ρ hρ0]
    simp only [hρ1, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp [M]
  let h : σ → MvPowerSeries σ K := fun i => ∑ l, P i l • g l
  have hhR : ∀ i, h i ∈ coeffSubring R σ := fun i => sum_smul_mem_coeffSubring R _ _ _ (hPR i) hgR
  have hh : ∀ i, VanishesBelowDegree 2 (h i - X i) := by
    intro i d hd
    rcases Nat.lt_or_ge d.degree 1 with h0 | h1
    · have : d = 0 := (Finsupp.degree_eq_zero_iff d).1 (by omega)
      subst this
      rw [map_sub, show coeff 0 (X i : MvPowerSeries σ K) = 0 by simp, sub_zero]
      simp only [h, map_sum, coeff_smul]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [coeff_zero_eq_constantCoeff_apply, hg0, mul_zero]
    · obtain ⟨m, rfl⟩ := exists_eq_single_of_degree_eq_one (show d.degree = 1 by omega)
      simp only [h, map_sub, map_sum, coeff_smul, hg1, coeff_X, Finsupp.single_left_inj one_ne_zero]
      rw [← Matrix.mul_apply, hPM, Matrix.one_apply]
      rcases eq_or_ne i m with rfl | hne
      · simp
      · simp [hne, hne.symm]
  obtain ⟨e, heR, he0, he⟩ := exists_subst_eq_X_of_vanishesBelowDegree_two_sub_X R h hh hhR
  have hes : HasSubst e := hasSubst_of_constantCoeff_zero he0
  let lin : σ → MvPowerSeries σ K := fun l => ∑ n, P l n • X n
  have hlin0 : ∀ l, constantCoeff (lin l) = 0 := fun l => by simp [lin]
  have hlinR : ∀ l, lin l ∈ coeffSubring R σ := fun l => sum_smul_mem_coeffSubring R _ _ _ (hPR l) (X_mem_coeffSubring R)
  have hlins : HasSubst lin := hasSubst_of_constantCoeff_zero hlin0
  let d : σ → MvPowerSeries σ K := fun m => subst lin (e m)
  have hdR : ∀ m, d m ∈ coeffSubring R σ := fun m => subst_mem_coeffSubring R hlins hlinR (heR m)
  have hd0 : ∀ m, constantCoeff (d m) = 0 := fun m => constantCoeff_subst_eq_zero hlins hlin0 (he0 m)
  have hds : HasSubst d := hasSubst_of_constantCoeff_zero hd0
  have hgh : ∀ i, g i = ∑ l, M i l • h l := fun i => by
    simp only [h]; rw [sum_smul_sum_smul_eq_sum_mul_smul, hMP, sum_one_apply_smul]
  have hdg : ∀ i, subst d (g i) = X i := by
    intro i
    have : subst d (g i) = subst lin (subst e (g i)) := by
      rw [subst_comp_subst_apply hes hlins]
    rw [this, hgh, subst_sum_smul hes]
    simp only [he]
    rw [subst_sum_smul hlins]
    simp only [subst_X hlins, lin]
    rw [sum_smul_sum_smul_eq_sum_mul_smul, hMP, sum_one_apply_smul]
  let c' : σ' → MvPowerSeries σ K := fun j => subst d (ρ j)
  refine ⟨c', fun j => subst_mem_coeffSubring R hds hdR (hρR j), fun j => constantCoeff_subst_eq_zero hds hd0 (hρ0 j), ?_⟩
  intro F
  have hcs : HasSubst c := hasSubst_of_constantCoeff_zero hc0
  have hc's : HasSubst c' := hasSubst_of_constantCoeff_zero fun j => constantCoeff_subst_eq_zero hds hd0 (hρ0 j)
  rw [subst_comp_subst_apply hcs hc's]
  have : (fun i => subst c' (c i)) = X := by
    funext i
    show subst (fun j => subst d (ρ j)) (c i) = X i
    rw [← subst_comp_subst_apply hρs hds]
    exact hdg i
  rw [this, subst_self]; rfl
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.VanishesBelowDegree
