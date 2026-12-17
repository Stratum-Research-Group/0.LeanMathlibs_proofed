import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussPointUnitRadius
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.RhoCharacterization
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem mem_span_singleton {R : Subalgebra vk.integer K} {g x : K} : x ∈ span R {g} ↔ ∃ r ∈ R, x = r * g := by
  unfold span
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, by rw [Subalgebra.smul_def]; rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, by rw [Subalgebra.smul_def]; rfl⟩

theorem mul_mem_span_image {O : Subalgebra vk.integer K} {S : Set K} {x : K} (c : K) (hx : x ∈ span O S) :
    c * x ∈ span O ((fun y => c * y) '' S) := by
  unfold span at *
  have e : ((fun y => c * y) '' S) = (LinearMap.mulLeft O c) '' S := rfl
  rw [e, Submodule.span_image]
  exact ⟨x, hx, rfl⟩

theorem eq_span_singleton_of_integralClosureIdeal_eq (hIcl : IntegralClosureOfIdealProperties vk) {R : Subalgebra vk.integer K} (hN : IsNormal R) {I : Set K} (_hIR : I ⊆ R)
    (hI : span R I = I) {g : K} (hg : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I = span R {g}) : I = span R {g} := by
  have hsub : I ⊆ span R {g} := by
    rw [← hg]
    intro x hx
    apply hIcl.span.2.2.1
    rw [hI]
    exact hx
  by_cases g0 : g = 0
  · subst g0
    have hz : span R ({0} : Set K) = {0} := by
      unfold span
      rw [Submodule.span_singleton_eq_bot.2 rfl]
      rfl
    rw [hz] at hsub ⊢
    apply Set.Subset.antisymm hsub
    rw [Set.singleton_subset_iff, ← hI]
    exact Submodule.zero_mem _
  · set I' : Set K := (fun y => g⁻¹ * y) '' I
    have hI'R : I' ⊆ R := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨r, hr, rfl⟩ := mem_span_singleton.1 (hsub hx)
      show g⁻¹ * (r * g) ∈ R
      rw [mul_comm r g, ← mul_assoc, inv_mul_cancel₀ g0, one_mul]
      exact hr
    have hgI : g ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I := by
      rw [hg]
      exact mem_span_singleton.2 ⟨1, R.one_mem, (one_mul g).symm⟩
    have h1 : (1 : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I' := by
      rw [hIcl.val]
      intro O hO hRO
      have := mul_mem_span_image (O := O) g⁻¹ ((hIcl.val.1 hgI) O hO hRO)
      rwa [inv_mul_cancel₀ g0] at this
    obtain ⟨-, n, hn⟩ := hIcl.sub hN hI'R h1
    rw [one_pow] at hn
    have h3 := mul_mem_span_image (O := R) g hn
    have e : (fun y => g * y) '' I' = I := by
      ext x
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        show g * (g⁻¹ * y) ∈ I
        rw [← mul_assoc, mul_inv_cancel₀ g0, one_mul]
        exact hy
      · intro hx
        refine ⟨g⁻¹ * x, ⟨x, hx, rfl⟩, ?_⟩
        show g * (g⁻¹ * x) = x
        rw [← mul_assoc, mul_inv_cancel₀ g0, one_mul]
    rw [e, mul_one, hI] at h3
    apply Set.Subset.antisymm hsub
    intro x hx
    obtain ⟨r, hr, rfl⟩ := mem_span_singleton.1 hx
    rw [← hI]
    have : r * g = (⟨r, hr⟩ : R) • g := rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span h3)

theorem integralClosureIdeal_span_singleton_of_isNormal (hIcl : IntegralClosureOfIdealProperties vk) {R : Subalgebra vk.integer K} (hN : IsNormal R) {I : Set K} {g : K}
    (h : I = span R {g}) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I = span R {g} := by
  rw [h, hIcl.span.2.1, hIcl.princ hN]

theorem exists_mem_left_of_forall₂ {α β : Type*} {P : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : List.Forall₂ P l₁ l₂)
    {b : β} (hb : b ∈ l₂) : ∃ a ∈ l₁, P a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.1 hb with rfl | h
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hP⟩ := ih h
      exact ⟨a, List.mem_cons_of_mem _ ha, hP⟩

theorem isStable_of_samePresentations {j} {F : EquivariantVarietyWithBoundary vk K j} {V V' : ModelSpace vk K} {c : PresentationChain F V} {c' : PresentationChain F V'}
    (hsame : SamePresentations c c') {J : IdealSheaf vk K} (h : IsStable c V' J) : IsStable c' V' J := by
  refine ⟨h.1, h.2.1, fun m' hm' => ?_⟩
  obtain ⟨m, hm, hAt⟩ := exists_mem_left_of_forall₂ hsame hm'
  intro R hR p hp f hf
  rw [hAt R hR] at hp
  exact h.2.2 m hm R hR p hp f hf

end

variable [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem boundsIdealAt_of_isGaussPoint (hL : CubeTowers.AlgebraicLemmas vk) (hF : CubeTowers.FamilyLemmas vk) (hC : CubeTowers.LogTaylorCalculus vk) (A : LocalizedFrame vk) (W J : IdealSheaf vk A.K) (z ζ : A.Point)
    (hW : A.IsStableIdeal W) (hJ : A.IsStableIdeal J) (hz : z ∈ A.F.tube A.variety) (hg : A.c.IsGaussPoint z ζ) (hGd : HasLogCoordinatesAtCenter A.F W ζ)
    (hPr : IsPrincipalAtCenter A.F W J ζ) : A.BoundsIdealAt W J z := by
  have hX : IsSeparatedVariety A.variety := A.F.var
  have hMX : A.F.IsAdmissibleBlowup A.variety := (hL.model.self A.F).1
  have hoX : IsOpenSubspace A.variety A.variety := isOpenIn_self hL.var hX
  have hMs : A.F.IsAdmissibleBlowup (normalizedBlowup A.variety W) := hL.model.isModel_normalizedBlowup hMX hW.1
  obtain ⟨hVs, hIs, hMod, -, htube, hone⟩ := hL.model.var hMs
  have hos := isOpenIn_self hL.var hVs
  obtain ⟨-, c', htor, hsame⟩ := hF.chainLifts A.c hMX hoX A.F.inv W (normalizedBlowup A.variety W) hW hos
  have hInvW : IsStable A.c A.variety W := ⟨hW.1.1, hW.1.2.1, hW.2⟩
  have hInvJ : IsStable A.c A.variety J := ⟨hJ.1.1, hJ.1.2.1, hJ.2⟩
  have hEqc : IsEquivariant A.c (normalizedBlowup A.variety W) := (hF.chainProperties.isEquivariant_and_isEquivariant_blowup A.c hX A.F.inv hInvW).2
  have hz' : z ∈ A.F.tube (normalizedBlowup A.variety W) := by
    rw [htube]
    exact hz
  have hg' : c'.IsGaussPoint z ζ := (hF.gaussPointProperties.same A.c c' hMX hoX A.F.inv hVs hMod.1 hEqc rfl hsame
    (fun R hR h1 => ((hone R).1 ⟨hR, h1⟩).1) z hz' ζ).2 hg
  obtain ⟨z₀, ⟨hz₀, hzz₀⟩, -⟩ := hL.model.centre hMs hz
  obtain ⟨ξ, ⟨hξ, hζξ⟩, hξG⟩ := hGd
  have hGaussPoint := hF.gaussPointProperties.gaussPointOfAdmissibleBlowup c' hMs hos hIs z hz' ζ hg' z₀ hz₀ ξ hξ hzz₀ hζξ
  have hgood : HasLogCoordinates A.boundaryIdeal z₀ := hGaussPoint.2.1 hξG
  obtain ⟨ξ', ⟨hξ', hζξ'⟩, hP⟩ := hPr
  have hξe : ξ' = ξ := hL.valuation_point.cen_uniq hVs hξ' hξ hζξ' hζξ
  rw [hξe] at hP
  have hEqc' : IsEquivariant c' (normalizedBlowup A.variety W) := (hF.chainProperties.isEquivariant_and_isEquivariant_blowup c' hVs hIs (hF.chainProperties.pi c' hMs hos hIs).1).1
  have hInvP : IsStable A.c (normalizedBlowup A.variety W) (pullback A.variety J) := (hF.stability.pullI A.c hX A.F.inv hVs hIs hMod.1 hEqc).1 hInvJ
  have hInvP' : IsStable c' (normalizedBlowup A.variety W) (pullback A.variety J) := isStable_of_samePresentations hsame hInvP
  have hSI : IsStrictlyStable c' (normalizedBlowup A.variety W) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal (pullback A.variety J)) := (hF.stability.icl_rad c' hVs hIs hEqc' hInvP').1
  obtain ⟨g, hgξ⟩ := hP
  have hNξ : IsNormal ξ := (hL.base.pt (isPoint_of_mem_variety hL.var hVs hξ)).2.1
  have hPξ : IsPrincipalAt (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal (pullback A.variety J)) ξ := ⟨g, integralClosureIdeal_span_singleton_of_isNormal hL.icl hNξ hgξ⟩
  obtain ⟨g', hg'⟩ := hGaussPoint.2.2.2.2.2.1 _ hSI hPξ
  have hNz : IsNormal z₀ := (hL.base.pt (isPoint_of_mem_variety hL.var hVs hz₀)).2.1
  obtain ⟨hIdealSubset, hIs', -⟩ := hL.idls.at_pt hos hInvP.1 hz₀
  have hPz : IsPrincipalAt (pullback A.variety J) z₀ := ⟨g', eq_span_singleton_of_integralClosureIdeal_eq hL.icl hNz hIdealSubset hIs' hg'⟩
  exact hC.cn.pr_see A.pp hW.1 hJ.1 hz ⟨z₀, ⟨hz₀, hzz₀⟩, hgood⟩ ⟨z₀, ⟨hz₀, hzz₀⟩, hPz⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.RhoCharacterization
