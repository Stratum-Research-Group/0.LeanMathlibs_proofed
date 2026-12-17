import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.BoundedElements
open scoped NNReal
open MvPolynomial

set_option synthInstance.maxHeartbeats 200000

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NearFibers

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {K' : Subfield M} {e : ℕ} {s : Fin e → M}
variable {r : ℕ} {K1 : Subfield M} {β : Fin r → M}

lemma normalizedLift_C (z : localField K') : fractionalPart K' e (C z) = algebraMap (localField K') (FunctionField K' e) z := by
  rw [IsScalarTower.algebraMap_apply (localField K') (MvPolynomial (Fin e) (localField K')) (FunctionField K' e),
    MvPolynomial.algebraMap_eq]

lemma reduction_C (t : K') : reduction K' (C t : MvPolynomial (Fin e) K') = C (initialRadius K' t) := by
  ext I; rw [coeff_residueMap, coeff_C, coeff_C]; split_ifs <;> simp [residueMap_zero]

lemma GeneratorSystem.mem_unitBall_const (H : GeneratorSystem K' s) (t : K') (ht : ‖(t : M)‖ ≤ 1) :
    MemScalars K' s (t : M) ∧ radius K' s (t : M) = algebraMap (localField K') (FunctionField K' e) (initialRadius K' t) := by
  have hI : IntegralPart K' (C t : MvPolynomial (Fin e) K') := fun I => by
    rw [coeff_C]; split_ifs
    · exact ht
    · simp
  have key := H.mem_unitBall_of_polynomial hI
  rw [aeval_C, reduction_C, normalizedLift_C] at key
  exact key

lemma exists_linearIndependent_subset {V : Type*} [AddCommGroup V] [Module (localField K') V] {ι : Type*} [Fintype ι]
    (W : ι → V) : ∃ (T : ℕ) (kk : Fin T → ι), LinearIndependent (localField K') (W ∘ kk) ∧
      ∀ i, W i ∈ Submodule.span (localField K') (Set.range (W ∘ kk)) := by
  classical
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent (localField K') (Set.range W)
  have hfin : b.Finite := (Set.finite_range W).subset hb
  haveI := hfin.fintype
  set eqv := Fintype.equivFin b
  have hch : ∀ q : Fin (Fintype.card b), ∃ i, W i = (eqv.symm q).1 := fun q => hb (eqv.symm q).2
  choose kk hkk using hch
  have hfun : W ∘ kk = Subtype.val ∘ eqv.symm := funext fun q => hkk q
  refine ⟨Fintype.card b, kk, ?_, ?_⟩
  · rw [hfun]; exact hli.comp _ eqv.symm.injective
  · intro i
    have hr : Set.range (W ∘ kk) = b := by
      rw [hfun, Set.range_comp, Equiv.range_eq_univ, Set.image_univ, Subtype.range_coe]
    rw [hr, hspan]; exact Submodule.subset_span ⟨i, rfl⟩

lemma GeneratorSystem.sub_orthonormal (H : GeneratorSystem K' s) (hβ : BasisData K' K1 s β)
    (hsurj : ∀ x : ℝ, 0 ≤ x → ∃ y ∈ K', ‖y‖ = x) {N T : ℕ} (w : Fin T → Fin N → M)
    (W : Fin T → Fin N → Fin r → FunctionField K' e) (hw : ∀ q l, representative K' s β (w q l) (W q l))
    (hind : LinearIndependent (localField K') W) (a : Fin T → K') (q : Fin T) :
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
  set b : Fin T → K' := fun q => a q / ϖ'
  have hbM : ∀ q, ((b q : K') : M) = (a q : M) / ϖ := fun q => by
    change ((a q / ϖ' : K') : M) = _; rw [Subfield.coe_div]
  have hb1 : ∀ q, ‖((b q : K') : M)‖ ≤ 1 := fun q => by
    rw [hbM, norm_div, hϖ, div_le_one hA0]; exact hq₁ q (Finset.mem_univ _)
  have hbq₁ : ‖((b q₁ : K') : M)‖ = 1 := by rw [hbM, norm_div, hϖ, div_self hA0.ne']
  have hres : ∀ l, ∑ q, (fun i => radius K' s ((b q : K') : M) * W q l i) = 0 := by
    intro l
    have hR := H.isRepresentative_sum Finset.univ (fun q => ((b q : K') : M) * w q l)
      (fun q => fun i => radius K' s ((b q : K') : M) * W q l i)
      (fun q _ => H.isRepresentative_mul_left (H.mem_unitBall_const _ (hb1 q)).1 (hw q l))
    have hsmall : ‖∑ q, ((b q : K') : M) * w q l‖ < 1 := by
      have hx : ∑ q, ((b q : K') : M) * w q l = (ϖ)⁻¹ * (∑ q, (a q : M) • w q) l := by
        rw [Finset.sum_apply, Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _
        rw [hbM, Pi.smul_apply, smul_eq_mul]; ring
      rw [hx, norm_mul, norm_inv, hϖ]
      rw [inv_mul_lt_iff₀ hA0, mul_one]
      exact lt_of_le_of_lt (norm_le_pi_norm _ l) hAS
    exact H.isRepresentative_unique hβ hR ((H.isRepresentative_zero_iff hβ).2 hsmall)
  have hsum : ∑ q, initialRadius K' (b q) • W q = 0 := by
    funext l i
    have hc := congrFun (hres l) i
    simp only [Finset.sum_apply, Pi.zero_apply] at hc ⊢
    rw [← hc]; apply Finset.sum_congr rfl; intro q _
    rw [Pi.smul_apply, Pi.smul_apply, Algebra.smul_def, (H.mem_unitBall_const _ (hb1 q)).2]
  have h0 := (Fintype.linearIndependent_iff.1 hind) _ hsum q₁
  rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NearFibers.reduction_eq_zero_iff K' _ (hb1 q₁), hbq₁] at h0
  exact lt_irrefl _ h0

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NearFibers
