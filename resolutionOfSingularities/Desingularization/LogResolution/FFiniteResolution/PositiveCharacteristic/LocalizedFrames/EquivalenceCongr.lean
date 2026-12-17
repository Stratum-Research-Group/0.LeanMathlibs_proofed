import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RadiusFunction
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace PointwiseLogOrderReductionSucc
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isRestriction_unique {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {i : K →ₐ[k] K'}
    {u : GlobalPresentations.SeminormPoint k K'} {w w' : GlobalPresentations.SeminormPoint k K} (h : IsRestriction i u w) (h' : IsRestriction i u w') : w = w' := by
  rcases w with ⟨R, v, _, _, _, _, _, _, _⟩
  rcases w' with ⟨R', v', _, _, _, _, _, _, _⟩
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  simp only at h1 h2 h1' h2'
  subst h1; subst h1'
  have : v = v' := funext fun f => (h2 f).trans (h2' f).symm
  subst this; rfl

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {s s' : IdealSheaf k K} {w : GlobalPresentations.SeminormPoint k K}

theorem modelControlsIdealAt_congr (J : IdealSheaf k K) (h : ∀ R, IsCenterOnBlowup F s w R ↔ IsCenterOnBlowup F s' w R) : ModelControlsIdealAt F s J w ↔ ModelControlsIdealAt F s' J w := by
  unfold ModelControlsIdealAt
  constructor
  · rintro ⟨R, hR, hc, ht⟩
    obtain ⟨hR', -⟩ := (h R).1 ⟨hR, hc⟩
    exact ⟨R, hR', hc, ht⟩
  · rintro ⟨R, hR, hc, ht⟩
    obtain ⟨hR', -⟩ := (h R).2 ⟨hR, hc⟩
    exact ⟨R, hR', hc, ht⟩

theorem isLogRegularAtCenter_congr (h : ∀ R, IsCenterOnBlowup F s w R ↔ IsCenterOnBlowup F s' w R) : IsLogRegularAtCenter F s w ↔ IsLogRegularAtCenter F s' w := by
  unfold IsLogRegularAtCenter; simp_rw [h]

theorem maxDerivNorm_congr (J : IdealSheaf k K) (n : ℕ) (h : ∀ R, IsCenterOnBlowup F s w R ↔ IsCenterOnBlowup F s' w R) : maxDerivNorm F s J n w = maxDerivNorm F s' J n w := by
  unfold maxDerivNorm; simp_rw [h]

theorem ballSup_congr (J : IdealSheaf k K) (r : ℝ) (h : ∀ R, IsCenterOnBlowup F s w R ↔ IsCenterOnBlowup F s' w R) : ballSup F s J r w = ballSup F s' J r w := by
  unfold ballSup; simp_rw [h]
end

theorem gammaRadius_congr (A : LocalizedFrame k) {s s' : IdealSheaf k A.K} {w : A.Point} (I : IdealSheaf k A.K) (ν : ℕ)
    (h : ∀ R, IsCenterOnBlowup A.F s w R ↔ IsCenterOnBlowup A.F s' w R) : gammaRadius A s I ν w = gammaRadius A s' I ν w := by
  unfold gammaRadius; simp_rw [maxDerivNorm_congr I _ h, ballSup_congr I 1 h]

theorem dominates_trans {K : Type u} [Field K] [Algebra k K] {R S T : Subalgebra k K} (h1 : Dominates T S)
    (h2 : Dominates S R) : Dominates T R := ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem hasCenter_of_isRestriction_of_dominates {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {i : K →ₐ[k] K'}
    {u : GlobalPresentations.SeminormPoint k K'} {w : GlobalPresentations.SeminormPoint k K} (hr : IsRestriction i u w) {z : Subalgebra k K'} {y : Subalgebra k K}
    (hz : u.HasCenterOn z) (hd : Dominates z (y.map i)) : w.HasCenterOn y := by
  have hy : ∀ f ∈ y, i f ∈ z := fun f hf => hd.1 ⟨f, hf, rfl⟩
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · rw [hr.1]; exact hz.1 (hy f hf)
  · rw [hr.2 f]
    refine ⟨(hz.2 _ (hy f hf)).1, ?_⟩
    rw [(hz.2 _ (hy f hf)).2]
    constructor
    · intro hn hu
      apply hn
      refine ⟨hy f hf, fun h0 => hu.2.1 ?_, ?_⟩
      · exact (map_eq_zero_iff i i.toRingHom.injective).1 h0
      · rw [← map_inv₀]; exact hy _ hu.2.2
    · intro hn
      have : i f ∈ nonUnitsIn (y.map i) := by
        refine ⟨⟨f, hf, rfl⟩, fun hu => hn ⟨hf, fun h0 => hu.2.1 (by rw [h0, map_zero]), ?_⟩⟩
        obtain ⟨g, hg, hg'⟩ := hu.2.2
        rw [← map_inv₀] at hg'
        rw [← i.toRingHom.injective hg']; exact hg
      exact (hd.2 this).2

section
variable (Cc : OrderCalculus k) (A : LocalizedFrame k)
include Cc

theorem isLogRefinement_trans {s s₁ s₂ : IdealSheaf k A.K} (hs : A.IsStable s) (h1 : A.IsStable s₁) (h2 : A.IsStable s₂)
    (l1 : IsLogRefinement A.F s s₁) (l2 : IsLogRefinement A.F s₁ s₂) : IsLogRefinement A.F s s₂ := by
  intro w hw R S hR hS
  obtain ⟨T, hT, -⟩ := Cc.cn.ex h1.1 hw
  obtain ⟨d1, g1⟩ := l1 w hw R T hR hT
  obtain ⟨d2, g2⟩ := l2 w hw T S hT hS
  refine ⟨dominates_trans d2 d1, fun hg => ?_⟩
  have hTg := (Cc.lb.good A.pp hs.1 h1.1 hw hR hT hg (g1 hg)).1
  exact Cc.lb.trans A.pp hs.1 hR.1 hg (g1 hg) (g2 hTg)

theorem isPrincipalAtCenter_of_isLogRefinement {s₁ s₂ E : IdealSheaf k A.K} (h1 : A.IsStable s₁) (h2 : A.IsStable s₂) (l : IsLogRefinement A.F s₁ s₂) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) (h : IsPrincipalAtCenter A.F s₁ E w) : IsPrincipalAtCenter A.F s₂ E w := by
  obtain ⟨R, hR, hP⟩ := h
  obtain ⟨S, hS, -⟩ := Cc.cn.ex h2.1 hw
  exact ⟨S, hS, Cc.cn.pr_up h1.1 h2.1 hR.1 hS.1 (l w hw R S hR hS).1 hP⟩

theorem isEquivalentAt_of_isLogRefinement {s s' : IdealSheaf k A.K} (hs : A.IsStable s) (hs' : A.IsStable s') (l : IsLogRefinement A.F s s') {w : A.Point}
    (hw : w ∈ A.F.tube A.space) (hg : IsLogRegularAtCenter A.F s w) : A.IsEquivalentAt s s' w ∧ IsLogRegularAtCenter A.F s' w := by
  obtain ⟨R, hR, hgR⟩ := hg
  obtain ⟨S, hS, -⟩ := Cc.cn.ex hs'.1 hw
  have := Cc.lb.good A.pp hs.1 hs'.1 hw hR hS hgR ((l w hw R S hR hS).2 hgR)
  exact ⟨this.2.1, S, hS, this.1⟩

theorem isEquivalentAt_trans {a b c : IdealSheaf k A.K} (ha : A.IsStable a) (hb : A.IsStable b) (hc : A.IsStable c) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) (h1 : A.IsEquivalentAt a b w) (h2 : A.IsEquivalentAt b c w) : A.IsEquivalentAt a c w :=
  ⟨Cc.see.trans A a b c ha hb hc w hw h1.1 h2.1, Cc.see.trans A c b a hc hb ha w hw h2.2 h1.2⟩

theorem isLogRegularAtCenter_of_isDominatedAt {s J : IdealSheaf k A.K} (hs : A.IsStable s) (hJ : A.IsStable J) {w : A.Point} (hw : w ∈ A.F.tube A.space)
    (h : A.IsDominatedAt s J w) : IsLogRegularAtCenter A.F s w :=
  ((Cc.see.ops A s J J hs.1 hJ.1 hJ.1 w hw).2.2.2.2.1 h)

theorem isDominatedAt_self {s : IdealSheaf k A.K} (hs : A.IsStable s) {w : A.Point} (hw : w ∈ A.F.tube A.space) (h : IsLogRegularAtCenter A.F s w) :
    A.IsDominatedAt s s w :=
  ((Cc.see.ops A s s s hs.1 hs.1 hs.1 w hw).2.2.2.2.2 h).1

theorem isEquivalentAt_of_isCenterOnModel_iff {s s' : IdealSheaf k A.K} (hs : A.IsStable s) (hs' : A.IsStable s') {w : A.Point} (hw : w ∈ A.F.tube A.space)
    (h : ∀ R, IsCenterOnBlowup A.F s w R ↔ IsCenterOnBlowup A.F s' w R) (hg : IsLogRegularAtCenter A.F s w) : A.IsEquivalentAt s s' w := by
  have hg' : IsLogRegularAtCenter A.F s' w := (isLogRegularAtCenter_congr h).1 hg
  exact ⟨(modelControlsIdealAt_congr s' h).2 (isDominatedAt_self Cc A hs' hw hg'), (modelControlsIdealAt_congr s h).1 (isDominatedAt_self Cc A hs hw hg)⟩
end
end PointwiseLogOrderReductionSucc
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
