import Desingularization.SemistableReduction.ImmediateRadicialExtensions.ResidueRepresentationDivision
open scoped NNReal
open MvPolynomial

set_option synthInstance.maxHeartbeats 200000

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.GaussNormPoints

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {K' : Subfield M} {e : ℕ} {s : Fin e → M}
variable {r : ℕ} {K1 : Subfield M} {β : Fin r → M}
variable {p : ℕ} [Fact p.Prime] [CharP M p]

theorem IsGaussNormPoint.norm_le_one_of_minimal_distance (H : IsGaussNormPoint K' s) (hβ : IsDenseOrthonormalFamily K' K1 s β)
    (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖)
    (hsurj : ∀ x : ℝ, 0 ≤ x → ∃ y ∈ K', ‖y‖ = x)
    {N c d : ℕ} (α : Fin N → ℕ → Fin c → M) (hα : ∀ l i b, ‖α l i b‖ ≤ 1)
    (γd : Fin c → Fin N → Fin r → Fin r → M) (hγd : ∀ b l i' j, IsIntegralUnitDenominatorFraction K' s (γd b l i' j))
    (hγda : ∀ b l i', ‖α l d b * β i' ^ p ^ d - ∑ j, β j * γd b l i' j‖ < 1)
    {h : MvPolynomial (Fin e) K'} (hh : ‖aeval s h‖ = 1) {δ m v : ℕ}
    {T : ℕ} (w : Fin T → Fin N → M) (W : Fin T → Fin N → Fin r → ResidueFunctionField K' e)
    (hw : ∀ q l, RepresentsResidues K' s β (w q l) (W q l))
    (hlift : ∀ (y : Fin N → Fin r → ResidueFunctionField K' e) (z : Fin c → Fin r → MvPolynomial (Fin e) (residueField K')),
      (∀ b j, (z b j).totalDegree ≤ p ^ d * m * δ + v) →
      (∀ b j, ∑ l, ∑ i', reduceFraction K' s (γd b l i' j) * (toResidueFunctionField K' e (reduceCoeffs K' h) ^ m * y l i') ^ p ^ d =
        toResidueFunctionField K' e (z b j)) → y ∈ Submodule.span (residueField K') (Set.range W))
    (ξ : Fin N → M) (a : Fin T → K')
    (hmin : ∀ a' : Fin T → K', ‖ξ - ∑ q, (a q : M) • w q‖ ≤ ‖ξ - ∑ q, (a' q : M) • w q‖)
    (hnear : ∀ b, IsNearBoundedDegreeCombination K' s β h δ (p ^ d * m) v
      (∑ l, ∑ i ∈ Finset.range (d + 1), α l i b * (ξ - ∑ q, (a q : M) • w q) l ^ p ^ i)) :
    ‖ξ - ∑ q, (a q : M) • w q‖ ≤ 1 := by
  set X := ξ - ∑ q, (a q : M) • w q with hXd
  by_contra hA
  rw [not_le] at hA
  set A := ‖X‖
  have hA0 : 0 < A := lt_trans one_pos hA
  obtain ⟨ϖ, hϖK, hϖ⟩ := hsurj A hA0.le
  set ϖ' : K' := ⟨ϖ, hϖK⟩ with hϖ'd
  have hϖ'M : ((ϖ' : K') : M) = ϖ := rfl
  have hϖ0 : ϖ ≠ 0 := by intro h0; rw [h0, norm_zero] at hϖ; linarith
  have hXl : ∀ l, ‖X l‖ ≤ A := fun l => norm_le_pi_norm X l
  choose y hy using fun l => H.exists_representsResidues_of_norm_le_one hβ himm (x := X l / ϖ) (by
    rw [norm_div, hϖ]; exact div_le_one_of_le₀ (hXl l) hA0.le)
  have hϖDM : (((ϖ' ^ p ^ d : K') : M)) = ϖ ^ p ^ d := by rw [SubmonoidClass.coe_pow, hϖ'M]
  have hϖD : ‖((ϖ' ^ p ^ d : K') : M)‖ = A ^ p ^ d := by rw [hϖDM, norm_pow, hϖ]
  have hB : 1 ≤ A ^ p ^ d := one_le_pow₀ hA.le
  have hfm := fun b => H.exists_representsResidues_div_of_isNearBoundedDegreeCombination hβ hh hB (norm_sum_mul_pow_prime_pow_le α hα d X hA.le hXl b) (ϖ' ^ p ^ d) hϖD (hnear b)
  choose z hz hzR using hfm
  have hPR := fun b => H.representsResidues_sum_mul_pow_div_pow α hα γd hγd hγda X hA hXl ϖ hϖ y hy b
  have heq : ∀ b j, ∑ l, ∑ i', reduceFraction K' s (γd b l i' j) * y l i' ^ p ^ d =
      toResidueFunctionField K' e (z b j) / toResidueFunctionField K' e (reduceCoeffs K' h) ^ (p ^ d * m) := by
    intro b j
    have h2 := hzR b
    rw [hϖDM] at h2
    exact congrFun (H.representsResidues_unique hβ (hPR b) h2) j
  have hhr : toResidueFunctionField K' e (reduceCoeffs K' h) ≠ 0 := toResidueFunctionField_ne_zero ((H.norm_aeval_eq_one_iff h).1 hh).2
  have hmem := hlift y z hz (fun b j => by
    have : ∑ l, ∑ i', reduceFraction K' s (γd b l i' j) * (toResidueFunctionField K' e (reduceCoeffs K' h) ^ m * y l i') ^ p ^ d =
        toResidueFunctionField K' e (reduceCoeffs K' h) ^ (p ^ d * m) * ∑ l, ∑ i', reduceFraction K' s (γd b l i' j) * y l i' ^ p ^ d := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro l _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i' _
      rw [mul_pow, ← pow_mul, mul_comm m]; ring
    rw [this, heq, mul_div_cancel₀ _ (pow_ne_zero _ hhr)])
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun (residueField K')).1 hmem
  choose μt hμt1 hμt2 using fun q => exists_residueOrZero_eq K' (μ q)
  set c' : Fin N → M := ∑ q, ((μt q : K') : M) • w q with hc'd
  have hc'R : ∀ l, RepresentsResidues K' s β (c' l) (y l) := by
    intro l
    have hR := H.representsResidues_sum Finset.univ (fun q => ((μt q : K') : M) * w q l)
      (fun q => fun i => reduceFraction K' s ((μt q : K') : M) * W q l i)
      (fun q _ => H.representsResidues_mul_left (H.isIntegralUnitDenominatorFraction_coe_and_reduceFraction _ (hμt1 q)).1 (hw q l))
    have h1 : c' l = ∑ q, ((μt q : K') : M) * w q l := by
      rw [hc'd, Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul]
    have h2 : (∑ q, fun i => reduceFraction K' s ((μt q : K') : M) * W q l i) = y l := by
      rw [← hμ]; funext i
      simp only [Finset.sum_apply, Pi.smul_apply]
      apply Finset.sum_congr rfl; intro q _
      rw [(H.isIntegralUnitDenominatorFraction_coe_and_reduceFraction _ (hμt1 q)).2, hμt2, Algebra.smul_def]
    rw [h1, ← h2]; exact hR
  have hclose : ∀ l, ‖X l - ϖ * c' l‖ < A := by
    intro l
    have := H.norm_sub_lt_one_of_representsResidues hβ (hy l) (hc'R l)
    have e1 : X l - ϖ * c' l = ϖ * (X l / ϖ - c' l) := by field_simp
    rw [e1, norm_mul, hϖ]
    calc A * ‖X l / ϖ - c' l‖ < A * 1 := mul_lt_mul_of_pos_left this hA0
      _ = A := mul_one A
  set a' : Fin T → K' := fun q => a q + ϖ' * μt q with ha'd
  have hResidualEq : ξ - ∑ q, ((a' q : K') : M) • w q = fun l => X l - ϖ * c' l := by
    funext l
    have e2 : ∀ q, ((a' q : K') : M) = (a q : M) + ϖ * (μt q : M) := fun q => by
      rw [ha'd]; simp only [Subfield.coe_add, Subfield.coe_mul, hϖ'M]
    simp only [hXd, hc'd, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e2,
      Finset.mul_sum]
    rw [sub_sub]; congr 1; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl
    intro q _; ring
  have hm := hmin a'
  rw [hResidualEq] at hm
  have hlt : ‖(fun l => X l - ϖ * c' l : Fin N → M)‖ < A := (pi_norm_lt_iff hA0).2 hclose
  linarith

end Desingularization.SemistableReduction.AlgClosedValuedFields.GaussNormPoints
