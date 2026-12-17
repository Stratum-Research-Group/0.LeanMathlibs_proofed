import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationCompatibility.SemistableNormalForm
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω} {r s : ℕ}
  {x : Fin r → Ω} {W : Fin s → Ω} {θ : Ω}

theorem gaussValuation_apply (hsh : IsSemistableShape w C x W θ) (Q : MvPolynomial (Fin s) C) (hQ : Q ≠ 0) :
    ∃ γ : C, γ ≠ 0 ∧ w (evalWeight C W Q) = w (γ : Ω) := by
  classical
  have hne : Q.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 fun h => hQ (MvPolynomial.support_eq_empty.1 h)
  obtain ⟨d, hd, hmax⟩ := Q.support.exists_max_image (fun e => w ((Q.coeff e : C) : Ω)) hne
  have hγ : Q.coeff d ≠ 0 := MvPolynomial.mem_support_iff.1 hd
  refine ⟨Q.coeff d, hγ, ?_⟩
  have hγw : w ((Q.coeff d : C) : Ω) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]; exact_mod_cast hγ
  set Q' := MvPolynomial.C (Q.coeff d)⁻¹ * Q with hQ'
  have hc : ∀ e, ((Q'.coeff e : C) : Ω) = ((Q.coeff d : C) : Ω)⁻¹ * ((Q.coeff e : C) : Ω) := by
    intro e; rw [hQ', MvPolynomial.coeff_C_mul]; simp
  have hev : evalWeight C W Q' = ((Q.coeff d : C) : Ω)⁻¹ * evalWeight C W Q := by
    show MvPolynomial.aeval W (MvPolynomial.C _ * Q) = _
    rw [map_mul, MvPolynomial.aeval_C, map_inv₀]; rfl
  have h1 := hsh.2.1 Q' (fun e => ?_) ⟨d, ?_⟩
  · rw [hev, map_mul, map_inv₀] at h1
    exact ((inv_mul_eq_one₀ hγw).1 h1).symm
  · rw [hc, map_mul, map_inv₀]
    by_cases he : e ∈ Q.support
    · rw [inv_mul_le_iff₀ (pos_iff_ne_zero.2 hγw), mul_one]; exact hmax e he
    · have : Q.coeff e = 0 := by
        by_contra h; exact he (MvPolynomial.mem_support_iff.2 h)
      rw [this]; simp
  · rw [hc, map_mul, map_inv₀, inv_mul_cancel₀ hγw]

theorem sum_ne_zero_of_distinct_valuations {α : Type*} [DecidableEq α] (S : Finset α) (hS : S.Nonempty)
    (f : α → Ω) (h0 : ∀ a ∈ S, f a ≠ 0)
    (hd : ∀ a ∈ S, ∀ b ∈ S, w (f a) = w (f b) → a = b) : ∑ a ∈ S, f a ≠ 0 := by
  obtain ⟨a0, ha0, hmax⟩ := S.exists_max_image (fun a => w (f a)) hS
  intro hsum
  have hlt : w (∑ a ∈ S.erase a0, f a) < w (f a0) := by
    refine w.map_sum_lt ((w.ne_zero_iff).2 (h0 a0 ha0)) fun a ha => ?_
    exact lt_of_le_of_ne (hmax a (Finset.mem_of_mem_erase ha)) fun he =>
      Finset.ne_of_mem_erase ha (hd a (Finset.mem_of_mem_erase ha) a0 ha0 he)
  rw [← Finset.add_sum_erase S f ha0] at hsum
  have : f a0 = -∑ a ∈ S.erase a0, f a := eq_neg_of_add_eq_zero_left hsum
  rw [this, w.map_neg] at hlt
  exact lt_irrefl _ hlt

theorem aeval_sumElim (P : MvPolynomial (Fin r ⊕ Fin s) C) :
    MvPolynomial.aeval (Sum.elim x W) P =
      MvPolynomial.eval₂ (evalWeight C W) x (MvPolynomial.sumAlgEquiv C (Fin r) (Fin s) P) := by
  have : (MvPolynomial.aeval (Sum.elim x W)).toRingHom =
      (MvPolynomial.eval₂Hom (evalWeight C W) x).comp
        (MvPolynomial.sumAlgEquiv C (Fin r) (Fin s)).toRingEquiv.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      show MvPolynomial.aeval (Sum.elim x W) (MvPolynomial.C a) =
        MvPolynomial.eval₂ (evalWeight C W) x (MvPolynomial.sumAlgEquiv C (Fin r) (Fin s) (MvPolynomial.C a))
      rw [MvPolynomial.sumAlgEquiv_C_inl, MvPolynomial.eval₂_C, MvPolynomial.aeval_C]; simp [evalWeight]
    · rintro (i | l)
      · show MvPolynomial.aeval (Sum.elim x W) (MvPolynomial.X (Sum.inl i)) =
          MvPolynomial.eval₂ (evalWeight C W) x (MvPolynomial.sumAlgEquiv C (Fin r) (Fin s) (MvPolynomial.X (Sum.inl i)))
        rw [MvPolynomial.sumAlgEquiv_X_inl, MvPolynomial.eval₂_X, MvPolynomial.aeval_X]; rfl
      · show MvPolynomial.aeval (Sum.elim x W) (MvPolynomial.X (Sum.inr l)) =
          MvPolynomial.eval₂ (evalWeight C W) x (MvPolynomial.sumAlgEquiv C (Fin r) (Fin s) (MvPolynomial.X (Sum.inr l)))
        rw [MvPolynomial.sumAlgEquiv_X_inr, MvPolynomial.eval₂_C, MvPolynomial.aeval_X]; simp [evalWeight]
  exact DFunLike.congr_fun this P

theorem algebraicIndependent_of_shape (hsh : IsSemistableShape w C x W θ) : AlgebraicIndependent C (Sum.elim x W) := by
  classical
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hP0
  set Q := MvPolynomial.sumAlgEquiv C (Fin r) (Fin s) P with hQdef
  have hQ : Q ≠ 0 := fun h => hP0 ((MvPolynomial.sumAlgEquiv C (Fin r) (Fin s)).injective
    (by rw [← hQdef, h, map_zero]))
  rw [aeval_sumElim, ← hQdef, MvPolynomial.eval₂_eq'] at hP
  have hcoef : ∀ a ∈ Q.support, ∃ γ : C, γ ≠ 0 ∧ w (evalWeight C W (Q.coeff a)) = w (γ : Ω) :=
    fun a ha => gaussValuation_apply hsh _ (MvPolynomial.mem_support_iff.1 ha)
  choose γ hγ0 hγw using hcoef
  have hx0 := hsh.1.1
  have hxw : ∀ i, w (x i) ≠ 0 := fun i => (w.ne_zero_iff).2 (hx0 i)
  have hval : ∀ a (ha : a ∈ Q.support), w (evalWeight C W (Q.coeff a) * ∏ i, x i ^ a i) =
      w ((γ a ha : C) : Ω) * ∏ i, w (x i) ^ a i := by
    intro a ha; rw [map_mul, hγw a ha, map_prod]; simp [map_pow]
  have hγw0 : ∀ a (ha : a ∈ Q.support), w ((γ a ha : C) : Ω) ≠ 0 := by
    intro a ha; rw [Ne, Valuation.zero_iff]; exact_mod_cast hγ0 a ha
  refine sum_ne_zero_of_distinct_valuations (w := w) Q.support
    (Finset.nonempty_iff_ne_empty.2 fun h => hQ (MvPolynomial.support_eq_empty.1 h)) _ ?_ ?_ hP
  · intro a ha h
    have := hval a ha
    rw [h, map_zero] at this
    exact (mul_ne_zero (hγw0 a ha) (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hxw i)))
      this.symm
  · intro a ha b hb hab
    rw [hval a ha, hval b hb] at hab
    have hXa : ∏ i, w (x i) ^ a i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hxw i)
    have hXb : ∏ i, w (x i) ^ b i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hxw i)
    have hz := hsh.1.2 (fun i => (a i : ℤ) - b i) (γ b hb / γ a ha)
      (div_ne_zero (hγ0 b hb) (hγ0 a ha)) (by
        rw [Subfield.coe_div, map_div₀]
        have e : ∏ i, w (x i) ^ ((a i : ℤ) - b i) = (∏ i, w (x i) ^ a i) / ∏ i, w (x i) ^ b i := by
          rw [← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [zpow_sub₀ (hxw i), zpow_natCast, zpow_natCast]
        rw [e, div_eq_div_iff hXb (hγw0 a ha), mul_comm]
        exact hab)
    ext i
    have := congrFun hz i
    simp only [Pi.zero_apply, sub_eq_zero] at this
    exact_mod_cast this

end

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility
