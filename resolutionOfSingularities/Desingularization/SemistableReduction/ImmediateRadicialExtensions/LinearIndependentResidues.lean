import Desingularization.SemistableReduction.ImmediateRadicialExtensions.BoundedDegreeQuotient
open scoped NNReal
open MvPolynomial

set_option synthInstance.maxHeartbeats 200000

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.GaussNormPoints

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {K' : Subfield M} {e : ℕ} {s : Fin e → M}
variable {r : ℕ} {K1 : Subfield M} {β : Fin r → M}

lemma toResidueFunctionField_C (z : residueField K') : toResidueFunctionField K' e (C z) = algebraMap (residueField K') (ResidueFunctionField K' e) z := by
  rw [IsScalarTower.algebraMap_apply (residueField K') (MvPolynomial (Fin e) (residueField K')) (ResidueFunctionField K' e),
    MvPolynomial.algebraMap_eq]

lemma reduceCoeffs_C (t : K') : reduceCoeffs K' (C t : MvPolynomial (Fin e) K') = C (residueOrZero K' t) := by
  ext I; rw [coeff_reduceCoeffs, coeff_C, coeff_C]; split_ifs <;> simp [residueOrZero_zero]

lemma IsGaussNormPoint.isIntegralUnitDenominatorFraction_coe_and_reduceFraction (H : IsGaussNormPoint K' s) (t : K') (ht : ‖(t : M)‖ ≤ 1) :
    IsIntegralUnitDenominatorFraction K' s (t : M) ∧ reduceFraction K' s (t : M) = algebraMap (residueField K') (ResidueFunctionField K' e) (residueOrZero K' t) := by
  have hI : HasIntegralCoeffs K' (C t : MvPolynomial (Fin e) K') := fun I => by
    rw [coeff_C]; split_ifs
    · exact ht
    · simp
  have := H.reduceFraction_aeval hI
  rw [aeval_C, reduceCoeffs_C, toResidueFunctionField_C] at this
  exact this

lemma exists_linearIndependent_subfamily_spanning {V : Type*} [AddCommGroup V] [Module (residueField K') V] {ι : Type*} [Fintype ι]
    (W : ι → V) : ∃ (T : ℕ) (kk : Fin T → ι), LinearIndependent (residueField K') (W ∘ kk) ∧
      ∀ i, W i ∈ Submodule.span (residueField K') (Set.range (W ∘ kk)) := by
  classical
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent (residueField K') (Set.range W)
  have hfin : b.Finite := (Set.finite_range W).subset hb
  haveI := hfin.fintype
  set eq := Fintype.equivFin b
  have hch : ∀ q : Fin (Fintype.card b), ∃ i, W i = (eq.symm q).1 := fun q => hb (eq.symm q).2
  choose kk hkk using hch
  have hfun : W ∘ kk = Subtype.val ∘ eq.symm := funext fun q => hkk q
  refine ⟨Fintype.card b, kk, ?_, ?_⟩
  · rw [hfun]; exact hli.comp _ eq.symm.injective
  · intro i
    have hr : Set.range (W ∘ kk) = b := by
      rw [hfun, Set.range_comp, Equiv.range_eq_univ, Set.image_univ, Subtype.range_coe]
    rw [hr, hspan]; exact Submodule.subset_span ⟨i, rfl⟩

lemma IsGaussNormPoint.norm_coeff_le_norm_sum_smul_of_linearIndependent (H : IsGaussNormPoint K' s) (hβ : IsDenseOrthonormalFamily K' K1 s β)
    (hsurj : ∀ x : ℝ, 0 ≤ x → ∃ y ∈ K', ‖y‖ = x) {N T : ℕ} (w : Fin T → Fin N → M)
    (W : Fin T → Fin N → Fin r → ResidueFunctionField K' e) (hw : ∀ q l, RepresentsResidues K' s β (w q l) (W q l))
    (hind : LinearIndependent (residueField K') W) (a : Fin T → K') (q : Fin T) :
    ‖(a q : M)‖ ≤ ‖∑ q, (a q : M) • w q‖ := by
  by_contra hlt
  push_neg at hlt
  set S := ‖∑ q, (a q : M) • w q‖
  obtain ⟨q₁, -, hq₁⟩ := Finset.exists_max_image Finset.univ (fun q => ‖(a q : M)‖) ⟨q, Finset.mem_univ _⟩
  set A := ‖(a q₁ : M)‖
  have hAS : S < A := lt_of_lt_of_le hlt (hq₁ q (Finset.mem_univ _))
  have hA0 : 0 < A := lt_of_le_of_lt (norm_nonneg _) hAS
  obtain ⟨ϖ, hϖK, hϖ⟩ := hsurj A hA0.le
  set ϖ' : K' := ⟨ϖ, hϖK⟩
  have hϖ0 : (ϖ' : M) ≠ 0 := by
    intro h0; change ϖ = 0 at h0; rw [h0, norm_zero] at hϖ; exact hA0.ne hϖ
  set b : Fin T → K' := fun q => a q / ϖ'
  have hbM : ∀ q, ((b q : K') : M) = (a q : M) / ϖ := fun q => by
    change ((a q / ϖ' : K') : M) = _; rw [Subfield.coe_div]
  have hb1 : ∀ q, ‖((b q : K') : M)‖ ≤ 1 := fun q => by
    rw [hbM, norm_div, hϖ, div_le_one hA0]; exact hq₁ q (Finset.mem_univ _)
  have hbq₁ : ‖((b q₁ : K') : M)‖ = 1 := by rw [hbM, norm_div, hϖ, div_self hA0.ne']
  have hres : ∀ l, ∑ q, (fun i => reduceFraction K' s ((b q : K') : M) * W q l i) = 0 := by
    intro l
    have hR := H.representsResidues_sum Finset.univ (fun q => ((b q : K') : M) * w q l)
      (fun q => fun i => reduceFraction K' s ((b q : K') : M) * W q l i)
      (fun q _ => H.representsResidues_mul_left (H.isIntegralUnitDenominatorFraction_coe_and_reduceFraction _ (hb1 q)).1 (hw q l))
    have hsmall : ‖∑ q, ((b q : K') : M) * w q l‖ < 1 := by
      have : ∑ q, ((b q : K') : M) * w q l = (ϖ)⁻¹ * (∑ q, (a q : M) • w q) l := by
        rw [Finset.sum_apply, Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _
        rw [hbM, Pi.smul_apply, smul_eq_mul]; ring
      rw [this, norm_mul, norm_inv, hϖ]
      rw [inv_mul_lt_iff₀ hA0, mul_one]
      exact lt_of_le_of_lt (norm_le_pi_norm _ l) hAS
    exact H.representsResidues_unique hβ hR ((H.representsResidues_zero_iff hβ).2 hsmall)
  have hsum : ∑ q, residueOrZero K' (b q) • W q = 0 := by
    funext l i
    have := congrFun (hres l) i
    simp only [Finset.sum_apply, Pi.zero_apply] at this ⊢
    rw [← this]; apply Finset.sum_congr rfl; intro q _
    rw [Pi.smul_apply, Pi.smul_apply, Algebra.smul_def, (H.isIntegralUnitDenominatorFraction_coe_and_reduceFraction _ (hb1 q)).2]
  have h0 := (Fintype.linearIndependent_iff.1 hind) _ hsum q₁
  rw [residueOrZero_eq_zero_iff K' _ (hb1 q₁), hbq₁] at h0
  exact lt_irrefl _ h0

end Desingularization.SemistableReduction.AlgClosedValuedFields.GaussNormPoints
