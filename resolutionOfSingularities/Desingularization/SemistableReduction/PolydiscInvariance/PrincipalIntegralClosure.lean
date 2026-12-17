import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.UnitBallInvariance
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.RhoCriteria
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {g x : K} : x ∈ Desingularization.LogRegularModels.spanIn R {g} ↔ ∃ r ∈ R, x = r * g := by
  unfold Desingularization.LogRegularModels.spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, by rw [Subalgebra.smul_def]; rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, by rw [Subalgebra.smul_def]; rfl⟩

theorem mul_mem_spanIn_image {O : Subalgebra k K} {S : Set K} {x : K} (c : K) (hx : x ∈ Desingularization.LogRegularModels.spanIn O S) :
    c * x ∈ Desingularization.LogRegularModels.spanIn O ((fun y => c * y) '' S) := by
  unfold Desingularization.LogRegularModels.spanIn at *
  have e : ((fun y => c * y) '' S) = (LinearMap.mulLeft O c) '' S := rfl
  rw [e, Submodule.span_image]
  exact ⟨x, hx, rfl⟩

theorem eq_spanIn_singleton_of_integralClosure_eq (hIcl : IntegralClosureProperties k) {R : Subalgebra k K} (hN : IsNormal R) {I : Set K} (_hIR : I ⊆ R)
    (hI : Desingularization.LogRegularModels.spanIn R I = I) {g : K} (hg : Desingularization.LogRegularModels.integralClosureIdeal R I = Desingularization.LogRegularModels.spanIn R {g}) : I = Desingularization.LogRegularModels.spanIn R {g} := by
  have hsub : I ⊆ Desingularization.LogRegularModels.spanIn R {g} := by
    rw [← hg]
    intro x hx
    apply hIcl.span.2.2.1
    rw [hI]
    exact hx
  by_cases g0 : g = 0
  · subst g0
    have hz : Desingularization.LogRegularModels.spanIn R ({0} : Set K) = {0} := by
      unfold Desingularization.LogRegularModels.spanIn
      rw [Submodule.span_singleton_eq_bot.2 rfl]
      rfl
    rw [hz] at hsub ⊢
    apply Set.Subset.antisymm hsub
    rw [Set.singleton_subset_iff, ← hI]
    exact Submodule.zero_mem _
  · set I' : Set K := (fun y => g⁻¹ * y) '' I
    have hI'R : I' ⊆ R := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 (hsub hx)
      show g⁻¹ * (r * g) ∈ R
      rw [mul_comm r g, ← mul_assoc, inv_mul_cancel₀ g0, one_mul]
      exact hr
    have hgI : g ∈ Desingularization.LogRegularModels.integralClosureIdeal R I := by
      rw [hg]
      exact mem_spanIn_singleton_iff.2 ⟨1, R.one_mem, (one_mul g).symm⟩
    have h1 : (1 : K) ∈ Desingularization.LogRegularModels.integralClosureIdeal R I' := by
      rw [hIcl.val]
      intro O hO hRO
      have := mul_mem_spanIn_image (O := O) g⁻¹ ((hIcl.val.1 hgI) O hO hRO)
      rwa [inv_mul_cancel₀ g0] at this
    obtain ⟨-, n, hn⟩ := hIcl.sub hN hI'R h1
    rw [one_pow] at hn
    have h3 := mul_mem_spanIn_image (O := R) g hn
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
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hx
    rw [← hI]
    have : r * g = (⟨r, hr⟩ : R) • g := rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span h3)

theorem integralClosure_spanIn_singleton_eq (hIcl : IntegralClosureProperties k) {R : Subalgebra k K} (hN : IsNormal R) {I : Set K} {g : K}
    (h : I = Desingularization.LogRegularModels.spanIn R {g}) : Desingularization.LogRegularModels.integralClosureIdeal R I = Desingularization.LogRegularModels.spanIn R {g} := by
  rw [h, hIcl.span.2.1, hIcl.princ hN]

theorem exists_mem_of_forall₂_right {α β : Type*} {P : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : List.Forall₂ P l₁ l₂)
    {b : β} (hb : b ∈ l₂) : ∃ a ∈ l₁, P a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.1 hb with rfl | h
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hP⟩ := ih h
      exact ⟨a, List.mem_cons_of_mem _ ha, hP⟩

theorem inv_of_sameAt {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V V' : Desingularization.LogRegularModels.Model k K} {c : PresentationChain F V} {c' : PresentationChain F V'}
    (hsame : SamePresentations c c') {J : Desingularization.LogRegularModels.IdealSheaf k K} (h : IsStable c V' J) : IsStable c' V' J := by
  refine ⟨h.1, h.2.1, fun m' hm' => ?_⟩
  obtain ⟨m, hm, hAt⟩ := exists_mem_of_forall₂_right hsame hm'
  intro R hR p hp f hf
  rw [hAt R hR] at hp
  exact h.2.2 m hm R hR p hp f hf

end

variable [Desingularization.PerfectBaseField k]

theorem see_of_isGauss (hL : Cubes.LocalAlgebraInputs k) (hF : Cubes.FamilyResults k) (hC : Cubes.NormCalculus k) (A : LocalizedFrame k) (W J : Desingularization.LogRegularModels.IdealSheaf k A.K) (z ζ : A.Point)
    (hW : A.IsStable W) (hJ : A.IsStable J) (hz : z ∈ A.F.tube A.space) (hg : A.c.IsGaussPoint z ζ) (hGd : IsLogRegularAtCenterOnBlowup A.F W ζ)
    (hPr : IsPrincipalAtCenterOnBlowup A.F W J ζ) : A.ModelBoundsTaylorNorm W J z := by
  have hX : Desingularization.LogRegularModels.IsNormalVariety A.space := A.F.var
  have hMX : A.F.IsNormalizedBlowupModel A.space := (hL.model.self A.F).1
  have hoX : Desingularization.LogRegularModels.IsOpenSubspace A.space A.space := isOpenSubspace_self hL.var hX
  have hMs : A.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup A.space W) := hL.model.isModel_blowup hMX hW.1
  obtain ⟨hVs, hIs, hMod, -, htube, hone⟩ := hL.model.var hMs
  have hos := isOpenSubspace_self hL.var hVs
  obtain ⟨-, c', htor, hsame⟩ := hF.chainLifts A.c hMX hoX A.F.inv W (Desingularization.LogRegularModels.normalizedBlowup A.space W) hW hos
  have hInvW : IsStable A.c A.space W := ⟨hW.1.1, hW.1.2.1, hW.2⟩
  have hInvJ : IsStable A.c A.space J := ⟨hJ.1.1, hJ.1.2.1, hJ.2⟩
  have hEqc : IsEquivariant A.c (Desingularization.LogRegularModels.normalizedBlowup A.space W) := (hF.chainProperties.eqv_of_inv_blowup A.c hX A.F.inv hInvW).2
  have hz' : z ∈ A.F.tube (Desingularization.LogRegularModels.normalizedBlowup A.space W) := by
    rw [htube]
    exact hz
  have hg' : c'.IsGaussPoint z ζ := (hF.gaussPointProperties.same A.c c' hMX hoX A.F.inv hVs hMod.1 hEqc rfl hsame
    (fun R hR h1 => ((hone R).1 ⟨hR, h1⟩).1) z hz' ζ).2 hg
  obtain ⟨z₀, ⟨hz₀, hzz₀⟩, -⟩ := hL.model.centre hMs hz
  obtain ⟨ξ, ⟨hξ, hζξ⟩, hξG⟩ := hGd
  have hGaussPoint := hF.gaussPointProperties.gaussPointOfNormalizedBlowup c' hMs hos hIs z hz' ζ hg' z₀ hz₀ ξ hξ hzz₀ hζξ
  have hgood : Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal z₀ := hGaussPoint.2.1 hξG
  obtain ⟨ξ', ⟨hξ', hζξ'⟩, hP⟩ := hPr
  have hξe : ξ' = ξ := hL.valuation_point.cen_uniq hVs hξ' hξ hζξ' hζξ
  rw [hξe] at hP
  have hEqc' : IsEquivariant c' (Desingularization.LogRegularModels.normalizedBlowup A.space W) := (hF.chainProperties.eqv_of_inv_blowup c' hVs hIs (hF.chainProperties.pi c' hMs hos hIs).1).1
  have hInvP : IsStable A.c (Desingularization.LogRegularModels.normalizedBlowup A.space W) (Desingularization.LogRegularModels.pullback A.space J) :=
    (hF.stability.pullI A.c hX A.F.inv hVs hIs hMod.1 hEqc).1 hInvJ
  have hInvP' : IsStable c' (Desingularization.LogRegularModels.normalizedBlowup A.space W) (Desingularization.LogRegularModels.pullback A.space J) := inv_of_sameAt hsame hInvP
  have hSI : IsStrictlyStable c' (Desingularization.LogRegularModels.normalizedBlowup A.space W) (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal (Desingularization.LogRegularModels.pullback A.space J)) := (hF.stability.icl_rad c' hVs hIs hEqc' hInvP').1
  obtain ⟨g, hgξ⟩ := hP
  have hNξ : IsNormal ξ := (hL.base.pt (isPoint_of_mem hL.var hVs hξ)).2.1
  have hPξ : IsPrincipalAt (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal (Desingularization.LogRegularModels.pullback A.space J)) ξ := ⟨g, integralClosure_spanIn_singleton_eq hL.icl hNξ hgξ⟩
  obtain ⟨g', hg'⟩ := hGaussPoint.2.2.2.2.2.1 _ hSI hPξ
  have hNz : IsNormal z₀ := (hL.base.pt (isPoint_of_mem hL.var hVs hz₀)).2.1
  obtain ⟨hIdealSubset, hIs', -⟩ := hL.idls.at_pt hos hInvP.1 hz₀
  have hPz : IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space J) z₀ := ⟨g', eq_spanIn_singleton_of_integralClosure_eq hL.icl hNz hIdealSubset hIs' hg'⟩
  exact hC.cn.pr_see A.pp hW.1 hJ.1 hz ⟨z₀, ⟨hz₀, hzz₀⟩, hgood⟩ ⟨z₀, ⟨hz₀, hzz₀⟩, hPz⟩

end Desingularization.SemistableReduction.CubeTranslations.RhoCriteria
