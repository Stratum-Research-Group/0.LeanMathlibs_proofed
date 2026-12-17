import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.SumFinsuppEquivMonomials
open MvPowerSeries Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtension
universe u
variable {k : Type u} [Field k]

theorem ext_sumFinsuppEquiv_symm {σ : Type} {K : Type u} [Field K] {F G : MvPowerSeries (σ ⊕ σ) K}
    (h : ∀ a b, coeff ((sumFinsuppEquiv σ).symm (a, b)) F = coeff ((sumFinsuppEquiv σ).symm (a, b)) G) : F = G := by
  ext d
  have := h (sumFinsuppEquiv σ d).1 (sumFinsuppEquiv σ d).2
  rwa [Prod.mk.eta, Equiv.symm_apply_apply] at this

theorem coeff_monomial_zero_add_monomial {σ : Type} [DecidableEq σ] {K : Type u} [Field K] (b s : σ →₀ ℕ) (hs : s ≠ 0) (u w : K) :
    coeff b (monomial 0 u + monomial s w : MvPowerSeries σ K) = if b = 0 then u else if b = s then w else 0 := by
  simp only [map_add, coeff_monomial]
  by_cases h0 : b = 0
  · subst h0; simp [Ne.symm hs]
  · simp [h0]

theorem isGroupLaw_of_generatesOverPthPowers_of_translates (hA : PowerSeriesMapProperties k) {K : Type u} [Field K] [Algebra k K] {ι : Type} (p : LocalPresentation k K) (x : Fin p.N → K)
    (v : ι → K) : GeneratesOverPthPowers k (Sum.elim x v) → Translates p.τ x p.ε X p.T → (∀ b, p.τ (v b) = C (v b)) → p.IsGroupLaw := by
  intro hsep htr hv
  classical
  set L : Fin p.N → MvPowerSeries (Fin p.N ⊕ Fin p.N) K := fun i => X (Sum.inl i) + X (Sum.inr i) +
    (if p.ε i then C p.T * X (Sum.inl i) * X (Sum.inr i) else 0) with hLdef
  have hL : ∀ i, constantCoeff (L i) = 0 := by
    intro i; simp only [L]; split_ifs <;> simp
  have hLs : HasSubst L := hasSubst_of_constantCoeff_zero hL
  obtain ⟨τd, hτd⟩ := hA.exists_powerSeriesHom_compose p.τ p.τ
  have key : τd = substAlgHomComp L hL p.τ := by
    refine ext_of_generatesOverPthPowers (Sum.elim x v) _ _ hsep (fun f => ?_) (fun j => ?_)
    · rw [substAlgHomComp_apply, constantCoeff_subst_of_constantCoeff_eq_zero L hL, p.id0, hτd]; exact hA.dbl_move p.id0 p.id0 f
    rw [hτd, substAlgHomComp_apply]
    rcases j with i | b
    · simp only [Sum.elim_inl]
      set s : Fin p.N →₀ ℕ := Finsupp.single i 1
      have hs : s ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
      have h1 : subst L (1 : MvPowerSeries (Fin p.N) K) = 1 := by
        rw [← substAlgHom_apply hLs, map_one]
      cases he : p.ε i
      · have hx : p.τ (x i) = monomial 0 (x i) + monomial s p.T := by
          rw [htr i, he, monomial_zero_eq_C_apply, C_mul_X_eq_monomial]; rfl
        have hR : subst L (p.τ (x i)) = monomial ((sumFinsuppEquiv _).symm (0, 0)) (x i) +
            monomial ((sumFinsuppEquiv _).symm (s, 0)) p.T + monomial ((sumFinsuppEquiv _).symm (0, s)) p.T := by
          rw [monomial_sumFinsuppEquiv_symm_zero_zero, monomial_sumFinsuppEquiv_symm_single_zero, monomial_sumFinsuppEquiv_symm_zero_single, htr i, he]
          simp [subst_mul hLs, subst_add hLs, subst_X hLs, subst_C, L, he]; ring
        refine ext_sumFinsuppEquiv_symm fun a b => ?_
        rw [coeff_sumFinsuppEquiv_symm_compExpansion, hR, hx, coeff_monomial_zero_add_monomial b s hs, map_add, map_add, coeff_sumFinsuppEquiv_symm_monomial, coeff_sumFinsuppEquiv_symm_monomial,
          coeff_sumFinsuppEquiv_symm_monomial]
        by_cases hb0 : b = 0
        · subst hb0; rw [if_pos rfl, hx, coeff_monomial_zero_add_monomial a s hs]
          by_cases ha0 : a = 0
          · subst ha0; simp [Ne.symm hs]
          · by_cases has : a = s <;> simp [ha0, has, hs, Ne.symm hs]
        · by_cases hbs : b = s
          · subst hbs; rw [if_neg hb0, if_pos rfl, p.apply_radius, coeff_C]
            by_cases ha0 : a = 0 <;> simp [ha0, hb0]
          · rw [if_neg hb0, if_neg hbs, map_zero, map_zero]; simp [hb0, hbs]
      · have hx : p.τ (x i) = monomial 0 (x i) + monomial s (x i * p.T) := by
          rw [htr i, he, monomial_zero_eq_C_apply, C_mul_X_eq_monomial, ← C_mul_X_eq_monomial, ← C_mul_X_eq_monomial]
          simp only [if_true, map_mul]; ring
        have hR : subst L (p.τ (x i)) = monomial ((sumFinsuppEquiv _).symm (0, 0)) (x i) +
            monomial ((sumFinsuppEquiv _).symm (s, 0)) (x i * p.T) + monomial ((sumFinsuppEquiv _).symm (0, s)) (x i * p.T) +
            monomial ((sumFinsuppEquiv _).symm (s, s)) (x i * p.T * p.T) := by
          rw [monomial_sumFinsuppEquiv_symm_zero_zero, monomial_sumFinsuppEquiv_symm_single_zero, monomial_sumFinsuppEquiv_symm_zero_single, monomial_sumFinsuppEquiv_symm_single_single, htr i, he]
          simp [subst_mul hLs, subst_add hLs, subst_X hLs, subst_C, L, he, h1]; ring
        refine ext_sumFinsuppEquiv_symm fun a b => ?_
        rw [coeff_sumFinsuppEquiv_symm_compExpansion, hR, hx, coeff_monomial_zero_add_monomial b s hs, map_add, map_add, map_add, coeff_sumFinsuppEquiv_symm_monomial, coeff_sumFinsuppEquiv_symm_monomial,
          coeff_sumFinsuppEquiv_symm_monomial, coeff_sumFinsuppEquiv_symm_monomial]
        by_cases hb0 : b = 0
        · subst hb0; rw [if_pos rfl, hx, coeff_monomial_zero_add_monomial a s hs]
          by_cases ha0 : a = 0
          · subst ha0; simp [Ne.symm hs]
          · by_cases has : a = s <;> simp [ha0, has, hs, Ne.symm hs]
        · by_cases hbs : b = s
          · subst hbs; rw [if_neg hb0, if_pos rfl, map_mul, p.apply_radius, coeff_mul_C, hx, coeff_monomial_zero_add_monomial a _ hs]
            by_cases ha0 : a = 0
            · subst ha0; simp [hb0, Ne.symm hs]
            · by_cases has : a = s <;> simp [ha0, has, hb0, hs, Ne.symm hs]
          · rw [if_neg hb0, if_neg hbs, map_zero, map_zero]; simp [hb0, hbs]
    · simp only [Sum.elim_inr, hv b, subst_C]
      refine ext_sumFinsuppEquiv_symm fun a b' => ?_
      rw [coeff_sumFinsuppEquiv_symm_compExpansion, ← monomial_sumFinsuppEquiv_symm_zero_zero, coeff_sumFinsuppEquiv_symm_monomial, hv b, coeff_C]
      by_cases hb : b' = 0
      · subst hb; rw [if_pos rfl, hv b, coeff_C]; simp
      · rw [if_neg hb, map_zero, map_zero]; simp [hb]
  intro f
  rw [← hτd, key, substAlgHomComp_apply]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtension
