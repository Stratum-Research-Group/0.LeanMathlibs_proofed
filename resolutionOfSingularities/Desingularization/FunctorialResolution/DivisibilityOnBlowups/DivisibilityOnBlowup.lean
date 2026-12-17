import Desingularization.FunctorialResolution.DivisibilityOnBlowups.DivisibilityOnCharts
import Desingularization.FunctorialResolution.IntegralClosurePowers.BlowupChartData.BlowupChartData
import Desingularization.FunctorialResolution.CartierPullback.IsPrincipalCover.PrincipalCovers
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Desingularization.FunctorialResolution.IntegralClosurePowers

universe u

namespace Desingularization.FunctorialResolution.DivisibilityOnBlowups

theorem app_eq_zero_of_local {X S : Scheme.{u}} (π : X ⟶ S) (U : S.Opens) (s : Γ(S, U))
    (h : ∀ y ∈ π ⁻¹ᵁ U, ∃ (W : X.Opens) (hW : W ≤ π ⁻¹ᵁ U), y ∈ W ∧ π.appLE U W hW s = 0) :
    π.app U s = 0 := by
  refine X.IsSheaf.section_ext fun y hy => ?_
  obtain ⟨W, hW, hyW, h0⟩ := h y hy
  refine ⟨W, hW, hyW, ?_⟩
  rw [map_zero]
  exact h0

theorem dvd_of_dvd_on_blowup {S Y N : Scheme.{u}} (π : Y ⟶ S) (β : Y ⟶ N) (f : N ⟶ S) (hfac : β ≫ f = π)
    [QuasiCompact π] (J : N.IdealSheafData) (hβ : Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong β J)
    (U : S.affineOpens) (hV : IsAffineOpen (f ⁻¹ᵁ U.1)) (hsurj : Function.Surjective (f.app U.1))
    (hinj : Function.Injective (π.app U.1)) [IsNoetherianRing Γ(S, U.1)]
    (hloc : ∀ (m : Ideal Γ(S, U.1)) [m.IsMaximal],
      IsDomain (Localization.AtPrime m) ∧ IsIntegrallyClosed (Localization.AtPrime m))
    (t x : Γ(S, U.1)) (ht : t ∈ nonZeroDivisors Γ(S, U.1))
    (hx : ∀ (W : Y.Opens), IsAffineOpen W → ∀ hW : W ≤ π ⁻¹ᵁ U.1,
      ∃ m, π.appLE U.1 W hW x = π.appLE U.1 W hW t * m) :
    ∃ y, t * y = x := by
  classical
  subst hfac
  let V : N.affineOpens := ⟨f ⁻¹ᵁ U.1, hV⟩
  obtain ⟨D⟩ := Desingularization.FunctorialResolution.IntegralClosurePowers.nonempty_blowupChartData
    (b := β) (K := J) hβ V
  haveI : IsNoetherianRing Γ(N, (V : N.Opens)) :=
    isNoetherianRing_of_surjective _ _ (f.app U.1).hom hsurj
  obtain ⟨G, hG⟩ : (J.ideal V).FG := IsNoetherian.noetherian _
  let σ := Function.surjInv hsurj
  have hσ : ∀ a, f.app U.1 (σ a) = a := Function.surjInv_eq hsurj
  let F : Finset Γ(S, U.1) := G.image σ
  have hGJ : ∀ a ∈ G, a ∈ J.ideal V := fun a ha => hG ▸ Ideal.subset_span ha
  have hmapF : Ideal.map (f.app U.1).hom (Ideal.span (F : Set Γ(S, U.1))) = J.ideal V := by
    rw [Ideal.map_span, ← hG]
    congr 1
    ext b
    simp [F, Set.image_image, hσ]
  have hpre : (β ≫ f) ⁻¹ᵁ U.1 = β ⁻¹ᵁ (V : N.Opens) := Scheme.Hom.comp_preimage β f U.1
  have hle : ∀ a, D.chartOpen a ≤ (β ≫ f) ⁻¹ᵁ U.1 := fun a => (D.chartOpen_le a).trans hpre.ge
  have happLE : ∀ (W : Y.Opens) (hW : W ≤ β ⁻¹ᵁ (V : N.Opens)) (s : Γ(S, U.1)),
      (β ≫ f).appLE U.1 W (hW.trans hpre.ge) s = β.appLE (V : N.Opens) W hW (f.app U.1 s) := by
    intro W hW s
    rw [Scheme.Hom.comp_appLE, CommRingCat.comp_apply]
  have hcomp : IsCompact (((β ≫ f) ⁻¹ᵁ U.1 : Y.Opens) : Set Y) :=
    QuasiCompact.isCompact_preimage _ U.1.2 U.2.isCompact
  refine dvd_of_dvd_on_charts hloc t x ht F ?_ ?_
  · intro g hg
    obtain ⟨a, haG, rfl⟩ := Finset.mem_image.mp hg
    have ha := hGJ a haG
    obtain ⟨m, hm⟩ := hx (D.chartOpen a) (D.isAffineOpen_chartOpen a ha) (hle a)
    obtain ⟨n, r', hr', hnr⟩ := D.exists_pow_mul_eq a ha m
    obtain ⟨r, hr, rfl⟩ : ∃ r ∈ Ideal.span (F : Set Γ(S, U.1)) ^ n, (f.app U.1).hom r = r' := by
      refine (Ideal.mem_map_iff_of_surjective (f.app U.1).hom hsurj).mp ?_
      rw [Ideal.map_pow, hmapF]
      exact hr'
    have he0 : (β ≫ f).appLE U.1 (D.chartOpen a) (hle a) (σ a ^ n * x - t * r) = 0 := by
      rw [map_sub, map_mul, map_mul, map_pow, hm, happLE _ (D.chartOpen_le a), happLE _ (D.chartOpen_le a), hσ]
      change _ - _ * β.appLE (V : N.Opens) (D.chartOpen a) (hle a) ((f.app U.1).hom r) = 0
      rw [← hnr]
      ring
    have hb : Y.basicOpen ((β ≫ f).app U.1 (σ a)) ≤ D.chartOpen a := by
      rw [Scheme.Hom.app_eq_appLE, happLE _ hpre.le, hσ, Scheme.Hom.appLE, CommRingCat.comp_apply,
        Scheme.basicOpen_res]
      exact inf_le_right.trans (D.basicOpen_le_chartOpen a ha)
    have hres : ((β ≫ f).app U.1 (σ a ^ n * x - t * r)) |_ (Y.basicOpen ((β ≫ f).app U.1 (σ a))) = 0 := by
      have := congrArg (Y.presheaf.map (homOfLE hb).op) he0
      rw [map_zero, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map] at this
      exact this
    obtain ⟨k, hk⟩ := exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isCompact Y hcomp _ _ hres
    have hk' : σ a ^ k * (σ a ^ n * x - t * r) = 0 := by
      apply hinj
      rw [map_mul, map_pow, map_zero]
      exact hk
    refine ⟨k + n, σ a ^ k * r, ?_, ?_⟩
    · rw [pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.subset_span hg) k) hr
    · linear_combination hk'
  · intro e he
    apply hinj
    rw [map_zero]
    refine app_eq_zero_of_local (β ≫ f) U.1 e fun y hy => ?_
    obtain ⟨a, haG, hya⟩ := D.exists_mem_chartOpen (G : Set Γ(N, (V : N.Opens))) hG y hy
    have ha := hGJ a haG
    refine ⟨D.chartOpen a, hle a, hya, ?_⟩
    obtain ⟨k, hk⟩ := he (σ a) (Finset.mem_image_of_mem σ haG)
    have h1 := congrArg ((β ≫ f).appLE U.1 (D.chartOpen a) (hle a)) hk
    rw [map_mul, map_pow, map_zero, happLE _ (D.chartOpen_le a), hσ] at h1
    exact (mul_cancel_left_mem_nonZeroDivisors (pow_mem (D.appLE_mem_nonZeroDivisors a ha) k)).mp
      (h1.trans (mul_zero _).symm)

end Desingularization.FunctorialResolution.DivisibilityOnBlowups
