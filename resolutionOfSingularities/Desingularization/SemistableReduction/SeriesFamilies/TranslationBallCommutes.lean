import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.SubstCoeffsSwapMul
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies.TranslationBallCommutes
universe u

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem translationBallCommutes_of_coeffSpanProperties (hA : CoeffSpanProperties k) (hB : DeformationExtensionProperties k) : TranslationBallCommutes k := by
  intro K _ _ σ σ' ι _ _ R₀ R τ q x ε v T hτ hq hR₀ hsep htr hqv hTR hT0 hqR hx hv hTs
  classical
  obtain ⟨uT, huTR, huT1, hτT⟩ := hTs
  obtain ⟨hUTiR, hUT⟩ := hA.coefIn_inv (hasCoeffsIn_rename_embInl (σ' := σ') huTR)
    (by rw [constantCoeff_rename, huT1]; exact isUnitIn_one R)
  have hgex : ∀ i, ∃ gi : MvPowerSeries (σ ⊕ σ') K, HasCoeffsIn (R : Set K) gi ∧ killCompl (embInr σ σ') gi = X i ∧
      killCompl (embInl σ σ') gi = 0 ∧
      substCoeffsSwap q.toRingHom (τ (x i)) = (if ε i then rename (embInl σ σ') (τ (x i)) * (1 + rename (embInl σ σ') (τ T) * gi)
        else rename (embInl σ σ') (τ (x i)) + rename (embInl σ σ') (τ T) * gi) := by
    intro i
    have hxi := hx i
    have hqi := htr i
    cases hε : ε i
    · simp only [hε, Bool.false_eq_true, if_false] at hxi hqi ⊢
      obtain ⟨gi, h1, h2, h3, h4⟩ := exists_substCoeffsSwap_eq_rename_add_mul q.toRingHom hq hT0 hqR i hxi
        (by rw [hτ (x i)]; exact hqi) huT1 hUTiR hUT
      exact ⟨gi, h1, h2, h3, by rw [h4, hτT]⟩
    · simp only [hε, if_true] at hxi hqi ⊢
      obtain ⟨u, hu, hu1, hτx⟩ := hxi
      obtain ⟨gi, h1, h2, h3, h4⟩ := exists_substCoeffsSwap_C_mul_eq_rename_mul hR₀ hA q.toRingHom hq hT0 hTR hqR i (x i) hqi hu hu1 huT1 hUTiR hUT
      exact ⟨gi, h1, h2, h3, by rw [hτx, h4, hτT]⟩
  choose g hgR hgkR hgkL hgeq using hgex
  have hc0 : ∀ s, constantCoeff ((Sum.elim (fun i => X (Sum.inl i)) g : σ ⊕ σ' → MvPowerSeries (σ ⊕ σ') K) s) = 0 := by
    rintro (s | i)
    · simp
    · show constantCoeff (g i) = 0
      rw [← coeff_zero_eq_constantCoeff_apply]
      exact coeff_eq_zero_of_killCompl_embInl_eq_zero (hgkL i) 0 (by rw [splitExponent_zero]; rfl)
  have hc := hasSubst_of_constantCoeff_zero hc0
  obtain ⟨τ1, h1⟩ := hA.exists_powerSeriesHom_compose q τ
  obtain ⟨τ2, h2⟩ := hA.exists_powerSeriesHom_compose τ q
  let Lh : K →ₐ[k] MvPowerSeries (σ ⊕ σ') K := ((rename (Equiv.sumComm σ' σ)).restrictScalars k).comp τ1
  let Rh : K →ₐ[k] MvPowerSeries (σ ⊕ σ') K := ((substAlgHom hc).restrictScalars k).comp τ2
  have hLh : ∀ f, Lh f = substCoeffsSwap q.toRingHom (τ f) := fun f => by
    show rename (Equiv.sumComm σ' σ) (τ1 f) = _
    rw [h1]; rfl
  have hRh : ∀ f, Rh f = substAlgHom hc (substCoeffs τ.toRingHom (q f)) := fun f => by
    show substAlgHom hc (τ2 f) = _
    rw [h2]; rfl
  have hSL : ∀ A : MvPowerSeries σ K, substAlgHom hc (rename (embInl σ σ') A) = rename (embInl σ σ') A := by
    intro A
    rw [substAlgHom_apply, rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp _) hc]
    congr 1
    funext s
    simp [subst_X hc]
  have hSX : ∀ i, substAlgHom hc (X (Sum.inr i) : MvPowerSeries (σ ⊕ σ') K) = g i := fun i => by
    rw [substAlgHom_apply, subst_X hc]; rfl
  have hqk : ∀ c : k, q.toRingHom (algebraMap k K c) = C (algebraMap k K c) := fun c => by
    show q (algebraMap k K c) = _
    rw [q.commutes, MvPowerSeries.algebraMap_apply]
  have heq : Lh = Rh := by
    refine hB.uniq (Sum.elim x v) Lh Rh hsep ?_ ?_
    · intro f
      rw [hLh, hRh, substAlgHom_apply, Desingularization.SemistableReduction.BallFamilies.TranslationBallCommutes.constantCoeff_subst _ hc hc0, ← coeff_zero_eq_constantCoeff_apply,
        ← coeff_zero_eq_constantCoeff_apply, coeff_substCoeffsSwap, coeff_substCoeffs]
      simp only [splitExponent_zero, Prod.fst_zero, Prod.snd_zero, coeff_zero_eq_constantCoeff_apply]
      exact ((congrArg (fun y => constantCoeff (q y)) (hτ f)).trans (hq f)).trans
        ((congrArg (fun y => constantCoeff (τ y)) (hq f)).trans (hτ f)).symm
    · rintro (i | b)
      · simp only [Sum.elim_inl]
        rw [hLh, hRh, hgeq i, htr i]
        cases hε : ε i
        · simp only [Bool.false_eq_true, if_false, map_add, map_mul, substCoeffs_C, substCoeffs_X, hSL, hSX]
          rfl
        · simp only [if_true, map_add, map_mul, map_one, substCoeffs_C, substCoeffs_X, hSL, hSX]
          rfl
      · simp only [Sum.elim_inr]
        obtain ⟨w, hw, _, hτv⟩ := hv b
        rw [hLh, hRh, hqv b, substCoeffs_C, hSL, show τ.toRingHom (v b) = C (v b) * w from hτv, hτv,
          map_mul (substCoeffsSwap q.toRingHom), substCoeffsSwap_C, substCoeffsSwap_eq_rename_of_hasCoeffsIn_bot q.toRingHom hqk hw,
          show q.toRingHom (v b) = C (v b) from hqv b, map_mul (rename (embInl σ σ')), rename_C, rename_C]
  refine ⟨g, fun i => ⟨hgR i, fun d hd => ?_⟩, fun i d hd => coeff_eq_zero_of_killCompl_embInl_eq_zero (hgkL i) d hd, fun f => ?_⟩
  · exact coeff_eq_of_killCompl_embInr_eq (W' := X (Sum.inr i)) (by rw [hgkR i, killCompl_embInr_X_inr]) d hd
  · have e1 : substCoeffsSwap q.toRingHom (τ f) = subst (Sum.elim (fun i => X (Sum.inl i)) g) (compExpand τ q f) := by
      rw [← hLh, heq, hRh, substAlgHom_apply]; rfl
    refine Eq.trans (?_ : _ = substCoeffsSwap q.toRingHom (τ f)) e1
    ext d
    show coeff (splitExponent (Finsupp.equivMapDomain (Equiv.sumComm σ σ') d)).1
        (q (coeff (splitExponent (Finsupp.equivMapDomain (Equiv.sumComm σ σ') d)).2 (τ f))) = coeff d (substCoeffsSwap q.toRingHom (τ f))
    rw [coeff_substCoeffsSwap, splitExponent_equivMapDomain_sumComm]; rfl

end Desingularization.SemistableReduction.BallFamilies
