import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SumExponentEquiv
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TranslationGroupLaw
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem ext_sumExponentEquiv_symm {σ : Type} {K : Type u} [Field K] {F G : MvPowerSeries (σ ⊕ σ) K}
    (h : ∀ a b, coeff ((sumExponentEquiv σ).symm (a, b)) F = coeff ((sumExponentEquiv σ).symm (a, b)) G) : F = G := by
  ext d
  have := h (sumExponentEquiv σ d).1 (sumExponentEquiv σ d).2
  rwa [Prod.mk.eta, Equiv.symm_apply_apply] at this

theorem coeff_monomial_zero_add_monomial {σ : Type} [DecidableEq σ] {K : Type u} [Field K] (b s : σ →₀ ℕ) (hs : s ≠ 0) (u w : K) :
    coeff b (monomial 0 u + monomial s w : MvPowerSeries σ K) = if b = 0 then u else if b = s then w else 0 := by
  simp only [map_add, coeff_monomial]
  by_cases h0 : b = 0
  · subst h0; simp [Ne.symm hs]
  · simp [h0]

theorem hasGroupLaw_of_isSeparablyGenerated (hA : CoeffSpanProperties vk) {K : Type u} [Field K] [Algebra k K] {ι : Type} (p : LocalPresentation vk K) (x : Fin p.N → K)
    (v : ι → K) : IsSeparablyGenerated vk (Sum.elim x v) → IsTranslationBy p.τ x p.ε X p.T → (∀ b, p.τ (v b) = C (v b)) → p.HasGroupLaw := by
  intro hsep htr hv
  classical
  set L : Fin p.N → MvPowerSeries (Fin p.N ⊕ Fin p.N) K := fun i => X (Sum.inl i) + X (Sum.inr i) +
    (if p.ε i then C p.T * X (Sum.inl i) * X (Sum.inr i) else 0) with hLdef
  have hL : ∀ i, constantCoeff (L i) = 0 := by
    intro i; simp only [L]; split_ifs <;> simp
  have hLs : HasSubst L := hasSubst_of_constantCoeff_zero hL
  obtain ⟨τd, hτd⟩ := hA.exists_powerSeriesHom_compose p.τ p.τ
  have key : τd = substCompAlgHom L hL p.τ := by
    refine eq_of_constantCoeff_eq_of_isSeparablyGenerated (Sum.elim x v) _ _ hsep (fun f => ?_) (fun j => ?_)
    · rw [substCompAlgHom_apply, constantCoeff_subst L hL, p.id0, hτd]; exact hA.dbl_move p.id0 p.id0 f
    rw [hτd, substCompAlgHom_apply]
    rcases j with i | b
    · simp only [Sum.elim_inl]
      set s : Fin p.N →₀ ℕ := Finsupp.single i 1
      have hs : s ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
      have h1 : subst L (1 : MvPowerSeries (Fin p.N) K) = 1 := by
        rw [← substAlgHom_apply hLs, map_one]
      cases he : p.ε i
      · have hx : p.τ (x i) = monomial 0 (x i) + monomial s p.T := by
          rw [htr i, he, monomial_zero_eq_C_apply, C_mul_X_eq_monomial]; rfl
        have hR : subst L (p.τ (x i)) = monomial ((sumExponentEquiv _).symm (0, 0)) (x i) +
            monomial ((sumExponentEquiv _).symm (s, 0)) p.T + monomial ((sumExponentEquiv _).symm (0, s)) p.T := by
          rw [monomial_zero_zero_eq_C, monomial_single_zero_eq_C_mul_X_inl, monomial_zero_single_eq_C_mul_X_inr, htr i, he]
          simp [subst_mul hLs, subst_add hLs, subst_X hLs, subst_C, L, he]; ring
        refine ext_sumExponentEquiv_symm fun a b => ?_
        rw [coeff_sumFinsuppEquivProdFinsupp_symm_composeExpansions, hR, hx, coeff_monomial_zero_add_monomial b s hs, map_add, map_add, coeff_sumExponentEquiv_symm_monomial, coeff_sumExponentEquiv_symm_monomial,
          coeff_sumExponentEquiv_symm_monomial]
        by_cases hb0 : b = 0
        · subst hb0; rw [if_pos rfl, hx, coeff_monomial_zero_add_monomial a s hs]
          by_cases ha0 : a = 0
          · subst ha0; simp [Ne.symm hs]
          · by_cases has : a = s <;> simp [ha0, has, hs, Ne.symm hs]
        · by_cases hbs : b = s
          · subst hbs; rw [if_neg hb0, if_pos rfl, p.expansion_radius, coeff_C]
            by_cases ha0 : a = 0 <;> simp [ha0, hb0]
          · rw [if_neg hb0, if_neg hbs, map_zero, map_zero]; simp [hb0, hbs]
      · have hx : p.τ (x i) = monomial 0 (x i) + monomial s (x i * p.T) := by
          rw [htr i, he, monomial_zero_eq_C_apply, C_mul_X_eq_monomial, ← C_mul_X_eq_monomial, ← C_mul_X_eq_monomial]
          simp only [if_true, map_mul]; ring
        have hR : subst L (p.τ (x i)) = monomial ((sumExponentEquiv _).symm (0, 0)) (x i) +
            monomial ((sumExponentEquiv _).symm (s, 0)) (x i * p.T) + monomial ((sumExponentEquiv _).symm (0, s)) (x i * p.T) +
            monomial ((sumExponentEquiv _).symm (s, s)) (x i * p.T * p.T) := by
          rw [monomial_zero_zero_eq_C, monomial_single_zero_eq_C_mul_X_inl, monomial_zero_single_eq_C_mul_X_inr, monomial_single_single_eq_C_mul_X_mul_X, htr i, he]
          simp [subst_mul hLs, subst_add hLs, subst_X hLs, subst_C, L, he, h1]; ring
        refine ext_sumExponentEquiv_symm fun a b => ?_
        rw [coeff_sumFinsuppEquivProdFinsupp_symm_composeExpansions, hR, hx, coeff_monomial_zero_add_monomial b s hs, map_add, map_add, map_add, coeff_sumExponentEquiv_symm_monomial, coeff_sumExponentEquiv_symm_monomial,
          coeff_sumExponentEquiv_symm_monomial, coeff_sumExponentEquiv_symm_monomial]
        by_cases hb0 : b = 0
        · subst hb0; rw [if_pos rfl, hx, coeff_monomial_zero_add_monomial a s hs]
          by_cases ha0 : a = 0
          · subst ha0; simp [Ne.symm hs]
          · by_cases has : a = s <;> simp [ha0, has, hs, Ne.symm hs]
        · by_cases hbs : b = s
          · subst hbs; rw [if_neg hb0, if_pos rfl, map_mul, p.expansion_radius, coeff_mul_C, hx, coeff_monomial_zero_add_monomial a _ hs]
            by_cases ha0 : a = 0
            · subst ha0; simp [hb0, Ne.symm hs]
            · by_cases has : a = s <;> simp [ha0, has, hb0, hs, Ne.symm hs]
          · rw [if_neg hb0, if_neg hbs, map_zero, map_zero]; simp [hb0, hbs]
    · simp only [Sum.elim_inr, hv b, subst_C]
      refine ext_sumExponentEquiv_symm fun a b' => ?_
      rw [coeff_sumFinsuppEquivProdFinsupp_symm_composeExpansions, ← monomial_zero_zero_eq_C, coeff_sumExponentEquiv_symm_monomial, hv b, coeff_C]
      by_cases hb : b' = 0
      · subst hb; rw [if_pos rfl, hv b, coeff_C]; simp
      · rw [if_neg hb, map_zero, map_zero]; simp [hb]
  intro f
  rw [← hτd, key, substCompAlgHom_apply]

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TranslationGroupLaw
