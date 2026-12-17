import Foliation.Curves.Local.Derivations.UltrametricSums

open MvPolynomial

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω] [IsUltrametricDist Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem aeval_sumElim_eq (P : MvPolynomial (Fin F.valueRank ⊕ Fin F.residueTrdeg) k) :
    aeval (Sum.elim F.valueCoord F.residueCoord) P =
      eval₂ (aeval F.residueCoord).toRingHom F.valueCoord (sumAlgEquiv k (Fin F.valueRank) (Fin F.residueTrdeg) P) := by
  have h : (aeval (Sum.elim F.valueCoord F.residueCoord)).toRingHom =
      (eval₂Hom (aeval F.residueCoord).toRingHom F.valueCoord).comp
        (sumAlgEquiv k (Fin F.valueRank) (Fin F.residueTrdeg)).toRingEquiv.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      cases i with
      | inl i => simp
      | inr j => simp
  exact congrArg (fun f => f P) h

theorem xMonomial_norm_injective (hF : F.IsMonomialFrame) {α β : Fin F.valueRank →₀ ℕ}
    (h : ‖∏ i, F.valueCoord i ^ α i‖ = ‖∏ i, F.valueCoord i ^ β i‖) : α = β := by
  have hpos : ∀ i, 0 < ‖F.valueCoord i‖ := fun i => norm_pos_iff.mpr (hF.valueCoord_ne_zero i)
  have hlog : ∀ γ : Fin F.valueRank →₀ ℕ, Real.log ‖∏ i, F.valueCoord i ^ γ i‖ = ∑ i, (γ i : ℝ) * Real.log ‖F.valueCoord i‖ := by
    intro γ
    rw [norm_prod, Real.log_prod (fun i _ => by rw [norm_pow]; exact (pow_pos (hpos i) _).ne')]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_pow, Real.log_pow]
  have h2 := congrArg Real.log h
  rw [hlog, hlog] at h2
  have hsum : ∑ i, ((α i : ℚ) - (β i : ℚ)) • addValReal (F.valueCoord i) = 0 := by
    simp only [Rat.smul_def, addValReal]
    push_cast
    have : ∑ i, ((α i : ℝ) - (β i : ℝ)) * -Real.log ‖F.valueCoord i‖ =
        -(∑ i, (α i : ℝ) * Real.log ‖F.valueCoord i‖ - ∑ i, (β i : ℝ) * Real.log ‖F.valueCoord i‖) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [this, h2, sub_self, neg_zero]
  have := Fintype.linearIndependent_iff.mp hF.valueCoord_linearIndependent _ hsum
  ext i
  have hi := this i
  have : (α i : ℚ) = β i := sub_eq_zero.mp hi
  exact_mod_cast this

theorem algebraicIndependent_x_t (hF : F.IsMonomialFrame) : AlgebraicIndependent k (Sum.elim F.valueCoord F.residueCoord) := by
  classical
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  intro P hP
  by_contra hP0
  set Q := sumAlgEquiv k (Fin F.valueRank) (Fin F.residueTrdeg) P with hQ
  have hQ0 : Q ≠ 0 := by
    intro h; apply hP0
    have := congrArg (sumAlgEquiv k (Fin F.valueRank) (Fin F.residueTrdeg)).symm h
    simpa [hQ] using this
  have hsum : aeval (Sum.elim F.valueCoord F.residueCoord) P =
      ∑ α ∈ Q.support, (aeval F.residueCoord) (Q.coeff α) * ∏ i, F.valueCoord i ^ α i := by
    rw [aeval_sumElim_eq, eval₂_eq']
    rfl
  set f : (Fin F.valueRank →₀ ℕ) → Ω := fun α => (aeval F.residueCoord) (Q.coeff α) * ∏ i, F.valueCoord i ^ α i with hf
  have hnorm : ∀ α ∈ Q.support, ‖f α‖ = ‖∏ i, F.valueCoord i ^ α i‖ := by
    intro α hα
    rw [hf]; dsimp only
    rw [norm_mul, hF.residueCoord_algIndep _ (mem_support_iff.mp hα), one_mul]
  have hfne : ∀ α ∈ Q.support, f α ≠ 0 := by
    intro α hα h0
    have := hnorm α hα
    rw [h0, norm_zero] at this
    have hne : ∏ i, F.valueCoord i ^ α i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hF.valueCoord_ne_zero i)
    exact hne (norm_eq_zero.mp this.symm)
  have hsupp : Q.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]; exact hQ0
  obtain ⟨α0, hα0, hmax⟩ := Q.support.exists_max_image (fun α => ‖f α‖) hsupp
  have key := norm_sum_eq_max_of_distinct Q.support f
    (fun i hi j hj heq _ => xMonomial_norm_injective hF (by rw [← hnorm i hi, ← hnorm j hj]; exact heq))
    α0 hα0 hmax (hfne α0 hα0)
  rw [← hsum, hP, norm_zero] at key
  exact hfne α0 hα0 (norm_eq_zero.mp key.symm)

theorem r_add_d_le_trdeg (hF : F.IsMonomialFrame) : ((F.valueRank + F.residueTrdeg : ℕ) : Cardinal) ≤ Algebra.trdeg k K := by
  have hmem : ∀ i, Sum.elim F.valueCoord F.residueCoord i ∈ K := by
    intro i; cases i with
    | inl i => exact hF.valueCoord_mem i
    | inr j => exact hF.residueCoord_mem j
  let v : Fin F.valueRank ⊕ Fin F.residueTrdeg → K := fun i => ⟨Sum.elim F.valueCoord F.residueCoord i, hmem i⟩
  have hv : AlgebraicIndependent k v := by
    apply AlgebraicIndependent.of_comp K.val
    have : (K.val ∘ v) = Sum.elim F.valueCoord F.residueCoord := by funext i; rfl
    rw [this]; exact algebraicIndependent_x_t hF
  have := hv.lift_cardinalMk_le_trdeg
  simpa using this

end Foliation.Curves.Local.Derivations
