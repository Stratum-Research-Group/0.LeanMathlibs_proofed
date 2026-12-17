import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedTaylorPresentation
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CoeffMapSumSwap
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CommutesWithBall

namespace ExpansionCommutation
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ σ' : Type}

lemma coeffMapSumSwap_eq_add_C_mul {R : Subalgebra k K} (q : K →+* MvPowerSeries σ' K) (hq0 : ∀ f, constantCoeff (q f) = f) (T : K)
    (A : MvPowerSeries σ K) (hq : ∀ d₁ d₂, d₂ ≠ 0 → ∃ g ∈ R, coeff d₂ (q (coeff d₁ A)) = T * g) :
    ∃ H : MvPowerSeries (σ ⊕ σ') K, HasCoeffsIn (R : Set K) H ∧ killCompl (embInl σ σ') H = 0 ∧
      coeffMapSumSwap q A = rename (embInl σ σ') A + C T * H := by
  classical
  let H : MvPowerSeries (σ ⊕ σ') K := fun d =>
    if h : (splitMonomial d).2 = 0 then 0 else Classical.choose (hq (splitMonomial d).1 _ h)
  have hH : ∀ d, coeff d H = if h : (splitMonomial d).2 = 0 then 0 else Classical.choose (hq (splitMonomial d).1 _ h) :=
    fun d => rfl
  refine ⟨H, ?_, ?_, ?_⟩
  · intro d
    rw [hH]
    split_ifs with h
    · exact R.zero_mem
    · exact (Classical.choose_spec (hq (splitMonomial d).1 _ h)).1
  · ext x
    rw [coeff_killCompl, hH, map_zero]
    simp
  · ext d
    rw [coeff_qq, map_add, coeff_rename_embInl, coeff_C_mul, hH]
    split_ifs with h
    · rw [h, coeff_zero_eq_constantCoeff_apply, hq0]
      simp
    · rw [zero_add]
      exact (Classical.choose_spec (hq (splitMonomial d).1 _ h)).2

noncomputable def expandLeftThenRight (τp : K →ₐ[k] MvPowerSeries σ K) (τq : K →ₐ[k] MvPowerSeries σ' K) :
    K →ₐ[k] MvPowerSeries (σ ⊕ σ') K where
  toRingHom := (coeffMapSumSwap τq.toRingHom).comp τp.toRingHom
  commutes' c := by
    show coeffMapSumSwap τq.toRingHom (τp (algebraMap k K c)) = algebraMap k (MvPowerSeries (σ ⊕ σ') K) c
    rw [τp.commutes, MvPowerSeries.algebraMap_apply, qq_C]
    show rename _ (τq (algebraMap k K c)) = _
    rw [τq.commutes, MvPowerSeries.algebraMap_apply, rename_C, MvPowerSeries.algebraMap_apply]

noncomputable def expandRightThenLeft (τp : K →ₐ[k] MvPowerSeries σ K) (τq : K →ₐ[k] MvPowerSeries σ' K) :
    K →ₐ[k] MvPowerSeries (σ ⊕ σ') K where
  toRingHom := (coeffMapSumRingHom τp.toRingHom).comp τq.toRingHom
  commutes' c := by
    show coeffMapSumRingHom τp.toRingHom (τq (algebraMap k K c)) = algebraMap k (MvPowerSeries (σ ⊕ σ') K) c
    rw [τq.commutes, MvPowerSeries.algebraMap_apply, coeffMapSumRingHom_C]
    show rename _ (τp (algebraMap k K c)) = _
    rw [τp.commutes, MvPowerSeries.algebraMap_apply, rename_C, MvPowerSeries.algebraMap_apply]

end
end ExpansionCommutation

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ExpansionCommutation in
theorem mixedPresentationsCommute_of_uniqueOnPBasis (κ : Type u) [Field κ] [Desingularization.LogResolution.FFiniteCharPos κ] (hU : RingHomToPowerSeriesUniqueOnPBasis κ) (hEq : MixedPresentationHasCoeffsInChart κ) : MixedPresentationsCommute κ := by
  intro K _ _ A A' r r' Co C' T p q R hA hA' hE hE' hS hS' hTA hTA' hT0 hR hR' hp hq hpX hmod
  classical
  have hpE : p.PreservesSubalgebra R := (hEq K A Co T p hA hE hS hTA hp).2 R hR
  have hqE : q.PreservesSubalgebra R := (hEq K A' C' T q hA' hE' hS' hTA' hq).2 R hR'
  obtain ⟨-, -, e', hqX, hqθ, hqω⟩ := hq
  have hpT : p.τ T = C T := by
    rw [← hp.1]
    exact p.apply_radius
  have hA'R : ∀ x ∈ A', x ∈ R := by
    obtain ⟨P, -, rfl⟩ := hR'
    exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hωR : ∀ b, C'.ω b ∈ R := fun b => by
    obtain ⟨h, -⟩ := hE'
    have hb := h (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr b))))
    simp only [MixedCoordinates.finCoords, MixedCoordinates.allCoords, Equiv.symm_apply_apply, Sum.map_inr, Sum.elim_inr] at hb
    exact hA'R _ hb
  have tq : ∀ f, q.τ.toRingHom f = q.τ f := fun _ => rfl
  have tp : ∀ f, p.τ.toRingHom f = p.τ f := fun _ => rfl
  have hgθ : ∀ a, ∃ gi : MvPowerSeries (Fin p.N ⊕ Fin q.N) K, HasCoeffsIn (R : Set K) gi ∧
      killCompl (embInr (Fin p.N) (Fin q.N)) gi = X (e' (Sum.inl a)) ∧ killCompl (embInl (Fin p.N) (Fin q.N)) gi = 0 ∧
      coeffMapSumSwap q.τ.toRingHom (p.τ (C'.θ a)) = rename (embInl (Fin p.N) (Fin q.N)) (p.τ (C'.θ a)) + C T * gi := by
    intro a
    obtain ⟨H, h1, h2, h3⟩ := coeffMapSumSwap_eq_add_C_mul (R := R) q.τ.toRingHom q.id0 T (p.τ (C'.θ a)) (fun d₁ d₂ hd => by
      have h := hmod a d₁ d₂
      simp only [spanIn, SetLike.mem_coe, map_sub, coeff_C, if_neg hd, sub_zero] at h
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
      exact ⟨c, c.2, hc.symm.trans (by rw [Subalgebra.smul_def, smul_eq_mul, mul_comm])⟩)
    refine ⟨H, h1, ?_, h2, h3⟩
    have h4 := congrArg (killCompl (embInr (Fin p.N) (Fin q.N))) h3
    rw [killCompl_eR_qq, map_add, killCompl_eR_rename_eL, map_mul, killCompl_C, p.id0, tq, hqθ a, add_right_inj] at h4
    exact (eq_of_C_mul_eq_C_mul hT0 h4).symm
  have hgω : ∀ b, ∃ gi : MvPowerSeries (Fin p.N ⊕ Fin q.N) K, HasCoeffsIn (R : Set K) gi ∧
      killCompl (embInr (Fin p.N) (Fin q.N)) gi = X (e' (Sum.inr b)) ∧ killCompl (embInl (Fin p.N) (Fin q.N)) gi = 0 ∧
      coeffMapSumSwap q.τ.toRingHom (p.τ (C'.ω b)) = rename (embInl (Fin p.N) (Fin q.N)) (p.τ (C'.ω b)) + gi := by
    intro b
    obtain ⟨H, h1, h2, h3⟩ := coeffMapSumSwap_eq_add_C_mul (R := R) q.τ.toRingHom q.id0 1 (p.τ (C'.ω b))
      (fun d₁ d₂ _ => ⟨_, hqE _ (hpE _ (hωR b) d₁) d₂, (one_mul _).symm⟩)
    refine ⟨H, h1, ?_, h2, by rw [h3, map_one, one_mul]⟩
    have h4 := congrArg (killCompl (embInr (Fin p.N) (Fin q.N))) h3
    rw [killCompl_eR_qq, map_add, killCompl_eR_rename_eL, map_mul, killCompl_C, p.id0, tq, hqω b, add_right_inj, map_one, one_mul] at h4
    exact h4.symm
  choose gθ hθR hθkR hθkL hθeq using hgθ
  choose gω hωR' hωkR hωkL hωeq using hgω
  obtain ⟨g, hg, hgA, hgB⟩ : ∃ g : Fin q.N → MvPowerSeries (Fin p.N ⊕ Fin q.N) K,
      (∀ i, HasCoeffsIn (R : Set K) (g i) ∧ killCompl (embInr (Fin p.N) (Fin q.N)) (g i) = X i ∧
        killCompl (embInl (Fin p.N) (Fin q.N)) (g i) = 0) ∧
      (∀ a, g (e' (Sum.inl a)) = gθ a) ∧ ∀ b, g (e' (Sum.inr b)) = gω b := by
    refine ⟨fun i => Sum.elim gθ gω (e'.symm i), fun i => ?_, fun a => by simp, fun b => by simp⟩
    obtain ⟨s, rfl⟩ := e'.surjective i
    rcases s with a | b
    · simpa using ⟨hθR a, hθkR a, hθkL a⟩
    · simpa using ⟨hωR' b, hωkR b, hωkL b⟩
  have hc0 : ∀ s, constantCoeff ((Sum.elim (fun i => X (Sum.inl i)) g :
      Fin p.N ⊕ Fin q.N → MvPowerSeries (Fin p.N ⊕ Fin q.N) K) s) = 0 := by
    rintro (s | i)
    · simp
    · show constantCoeff (g i) = 0
      rw [← coeff_zero_eq_constantCoeff_apply]
      exact coeff_eq_zero_of_killCompl_eL_eq_zero (hg i).2.2 0 (by rw [splitMonomial_zero]; rfl)
  have hc := hasSubst_of_constantCoeff_zero hc0
  let Lh : K →+* MvPowerSeries (Fin p.N ⊕ Fin q.N) K := (expandLeftThenRight p.τ q.τ).toRingHom
  let Rh : K →+* MvPowerSeries (Fin p.N ⊕ Fin q.N) K :=
    (substAlgHom hc).toRingHom.comp (expandRightThenLeft p.τ q.τ).toRingHom
  have hLh : ∀ f, Lh f = coeffMapSumSwap q.τ.toRingHom (p.τ f) := fun f => rfl
  have hRh : ∀ f, Rh f = substAlgHom hc (coeffMapSumRingHom p.τ.toRingHom (q.τ f)) := fun f => rfl
  have hSL : ∀ B : MvPowerSeries (Fin p.N) K,
      substAlgHom hc (rename (embInl (Fin p.N) (Fin q.N)) B) = rename (embInl (Fin p.N) (Fin q.N)) B := by
    intro B
    rw [substAlgHom_apply, rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp _) hc]
    congr 1
    funext s
    simp [subst_X hc]
  have hSX : ∀ i, substAlgHom hc (X (Sum.inr i) : MvPowerSeries (Fin p.N ⊕ Fin q.N) K) = g i := fun i => by
    rw [substAlgHom_apply, subst_X hc]
    rfl
  have heq : Lh = Rh := by
    refine hU K C' hS' Lh Rh ?_ ?_ ?_
    · intro f
      rw [hLh, ← coeff_zero_eq_constantCoeff_apply, coeff_qq]
      simp only [splitMonomial_zero, Prod.fst_zero, Prod.snd_zero, coeff_zero_eq_constantCoeff_apply]
      rw [p.id0]
      exact q.id0 f
    · intro f
      rw [hRh, substAlgHom_apply, constantCoeff_subst_of_constantCoeff_eq_zero _ hc hc0, ← coeff_zero_eq_constantCoeff_apply, coeff_coeffMapSumRingHom]
      simp only [splitMonomial_zero, Prod.fst_zero, Prod.snd_zero, coeff_zero_eq_constantCoeff_apply]
      rw [q.id0]
      exact p.id0 f
    · rintro (i | a | b)
      · show Lh (C'.X i) = Rh (C'.X i)
        rw [hLh, hRh, hpX i, hqX i, qq_C, coeffMapSumRingHom_C, hSL, tq, tp, hqX i, hpX i, rename_C, rename_C]
      · show Lh (C'.θ a) = Rh (C'.θ a)
        rw [hLh, hRh, hθeq a, hqθ a, map_add, map_mul, coeffMapSumRingHom_C, coeffMapSumRingHom_C, coeffMapSumRingHom_X, map_add, map_mul, hSL, hSL, hSX, tp, tp,
          hpT, rename_C, hgA]
      · show Lh (C'.ω b) = Rh (C'.ω b)
        rw [hLh, hRh, hωeq b, hqω b, map_add, coeffMapSumRingHom_C, coeffMapSumRingHom_X, map_add, hSL, hSX, tp, hgB]
  refine ⟨g, fun i => ⟨(hg i).1, fun d hd => ?_⟩, fun i d hd => coeff_eq_zero_of_killCompl_eL_eq_zero (hg i).2.2 d hd, fun f => ?_⟩
  · exact coeff_eq_of_killCompl_eR_eq (W' := X (Sum.inr i)) (by rw [(hg i).2.1, killCompl_eR_X_inr]) d hd
  · have e1 : coeffMapSumSwap q.τ.toRingHom (p.τ f) = subst (Sum.elim (fun i => X (Sum.inl i)) g) (compExpansion p.τ q.τ f) := by
      rw [← hLh, heq, hRh, substAlgHom_apply]
      rfl
    refine Eq.trans (?_ : _ = coeffMapSumSwap q.τ.toRingHom (p.τ f)) e1
    ext d
    show coeff (splitMonomial (Finsupp.equivMapDomain (Equiv.sumComm (Fin p.N) (Fin q.N)) d)).1
        (q.τ (coeff (splitMonomial (Finsupp.equivMapDomain (Equiv.sumComm (Fin p.N) (Fin q.N)) d)).2 (p.τ f))) =
        coeff d (coeffMapSumSwap q.τ.toRingHom (p.τ f))
    rw [coeff_qq, splitMonomial_equivMapDomain_sumComm]
    rfl

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
