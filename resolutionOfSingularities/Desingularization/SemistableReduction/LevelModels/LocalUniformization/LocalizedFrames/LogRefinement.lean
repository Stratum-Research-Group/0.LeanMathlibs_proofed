import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.PointwisePrincipalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
namespace HasPointwisePrincipalizationSuccOfLower
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem isRestriction_unique {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {i : K →ₐ[k] K'}
    {u : GlobalPrincipalization.SeminormPoint vk K'} {w w' : GlobalPrincipalization.SeminormPoint vk K} (h : IsRestriction i u w) (h' : IsRestriction i u w') : w = w' := by
  rcases w with ⟨R, v, _, _, _, _, _, _, _⟩
  rcases w' with ⟨R', v', _, _, _, _, _, _, _⟩
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  simp only at h1 h2 h1' h2'
  subst h1; subst h1'
  have : v = v' := funext fun f => (h2 f).trans (h2' f).symm
  subst this; rfl

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j} {s s' : IdealSheaf vk K} {w : GlobalPrincipalization.SeminormPoint vk K}

theorem modelBoundsIdealAt_congr (J : IdealSheaf vk K) (h : ∀ R, IsCenterOnModel F s w R ↔ IsCenterOnModel F s' w R) : ModelBoundsIdealAt F s J w ↔ ModelBoundsIdealAt F s' J w := by
  unfold ModelBoundsIdealAt
  constructor
  · rintro ⟨R, hR, hc, ht⟩
    obtain ⟨hR', -⟩ := (h R).1 ⟨hR, hc⟩
    exact ⟨R, hR', hc, ht⟩
  · rintro ⟨R, hR, hc, ht⟩
    obtain ⟨hR', -⟩ := (h R).2 ⟨hR, hc⟩
    exact ⟨R, hR', hc, ht⟩

theorem hasLogCoordinatesAtCenter_congr (h : ∀ R, IsCenterOnModel F s w R ↔ IsCenterOnModel F s' w R) : HasLogCoordinatesAtCenter F s w ↔ HasLogCoordinatesAtCenter F s' w := by
  unfold HasLogCoordinatesAtCenter; simp_rw [h]

theorem maxTaylorCoeffNorm_congr (J : IdealSheaf vk K) (n : ℕ) (h : ∀ R, IsCenterOnModel F s w R ↔ IsCenterOnModel F s' w R) : maxTaylorCoeffNorm F s J n w = maxTaylorCoeffNorm F s' J n w := by
  unfold maxTaylorCoeffNorm; simp_rw [h]

theorem supNormOnBall_congr (J : IdealSheaf vk K) (r : ℝ) (h : ∀ R, IsCenterOnModel F s w R ↔ IsCenterOnModel F s' w R) : supNormOnBall F s J r w = supNormOnBall F s' J r w := by
  unfold supNormOnBall; simp_rw [h]
end

theorem gammaRadius_congr (A : LocalizedFrame vk) {s s' : IdealSheaf vk A.K} {w : A.Point} (I : IdealSheaf vk A.K) (ν : ℕ)
    (h : ∀ R, IsCenterOnModel A.F s w R ↔ IsCenterOnModel A.F s' w R) : gammaRadius A s I ν w = gammaRadius A s' I ν w := by
  unfold gammaRadius; simp_rw [maxTaylorCoeffNorm_congr I _ h, supNormOnBall_congr I 1 h]

theorem dominates_trans {K : Type u} [Field K] [Algebra k K] {R S T : Subalgebra vk.integer K} (h1 : Dominates T S)
    (h2 : Dominates S R) : Dominates T R := ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem hasCenter_of_isRestriction_of_dominates_map {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {i : K →ₐ[k] K'}
    {u : GlobalPrincipalization.SeminormPoint vk K'} {w : GlobalPrincipalization.SeminormPoint vk K} (hr : IsRestriction i u w) {z : Subalgebra vk.integer K'} {y : Subalgebra vk.integer K}
    (hz : u.HasCenter z) (hd : Dominates z (y.map (i.restrictScalars vk.integer))) : w.HasCenter y := by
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
      have : i f ∈ nonunitsIn (y.map (i.restrictScalars vk.integer)) := by
        refine ⟨⟨f, hf, rfl⟩, fun hu => hn ⟨hf, fun h0 => hu.2.1 (by rw [h0, map_zero]), ?_⟩⟩
        obtain ⟨g, hg, hg'⟩ := hu.2.2
        rw [← map_inv₀] at hg'
        rw [← i.toRingHom.injective hg']; exact hg
      exact (hd.2 this).2

section
variable (Cc : LogTaylorCalculus vk) (A : LocalizedFrame vk)
include Cc

theorem isLogRefinement_trans {s s₁ s₂ : IdealSheaf vk A.K} (hs : A.IsStableIdeal s) (h1 : A.IsStableIdeal s₁) (h2 : A.IsStableIdeal s₂)
    (l1 : IsLogRefinement A.F s s₁) (l2 : IsLogRefinement A.F s₁ s₂) : IsLogRefinement A.F s s₂ := by
  intro w hw R S hR hS
  obtain ⟨T, hT, -⟩ := Cc.cn.ex h1.1 hw
  obtain ⟨d1, g1⟩ := l1 w hw R T hR hT
  obtain ⟨d2, g2⟩ := l2 w hw T S hT hS
  refine ⟨dominates_trans d2 d1, fun hg => ?_⟩
  have hTg := (Cc.lb.good A.pp hs.1 h1.1 hw hR hT hg (g1 hg)).1
  exact Cc.lb.trans A.pp hs.1 hR.1 hg (g1 hg) (g2 hTg)

theorem isPrincipalAtCenter_of_isLogRefinement {s₁ s₂ E : IdealSheaf vk A.K} (h1 : A.IsStableIdeal s₁) (h2 : A.IsStableIdeal s₂) (l : IsLogRefinement A.F s₁ s₂) {w : A.Point}
    (hw : w ∈ A.F.tube A.variety) (h : IsPrincipalAtCenter A.F s₁ E w) : IsPrincipalAtCenter A.F s₂ E w := by
  obtain ⟨R, hR, hP⟩ := h
  obtain ⟨S, hS, -⟩ := Cc.cn.ex h2.1 hw
  exact ⟨S, hS, Cc.cn.pr_up h1.1 h2.1 hR.1 hS.1 (l w hw R S hR hS).1 hP⟩

theorem equivalentAt_and_hasLogCoordinatesAtCenter_of_isLogRefinement {s s' : IdealSheaf vk A.K} (hs : A.IsStableIdeal s) (hs' : A.IsStableIdeal s') (l : IsLogRefinement A.F s s') {w : A.Point}
    (hw : w ∈ A.F.tube A.variety) (hg : HasLogCoordinatesAtCenter A.F s w) : A.EquivalentAt s s' w ∧ HasLogCoordinatesAtCenter A.F s' w := by
  obtain ⟨R, hR, hgR⟩ := hg
  obtain ⟨S, hS, -⟩ := Cc.cn.ex hs'.1 hw
  have := Cc.lb.good A.pp hs.1 hs'.1 hw hR hS hgR ((l w hw R S hR hS).2 hgR)
  exact ⟨this.2.1, S, hS, this.1⟩

theorem equivalentAt_trans {a b c : IdealSheaf vk A.K} (ha : A.IsStableIdeal a) (hb : A.IsStableIdeal b) (hc : A.IsStableIdeal c) {w : A.Point}
    (hw : w ∈ A.F.tube A.variety) (h1 : A.EquivalentAt a b w) (h2 : A.EquivalentAt b c w) : A.EquivalentAt a c w :=
  ⟨Cc.see.trans A a b c ha hb hc w hw h1.1 h2.1, Cc.see.trans A c b a hc hb ha w hw h2.2 h1.2⟩

theorem hasLogCoordinatesAtCenter_of_boundsIdealAt {s J : IdealSheaf vk A.K} (hs : A.IsStableIdeal s) (hJ : A.IsStableIdeal J) {w : A.Point} (hw : w ∈ A.F.tube A.variety)
    (h : A.BoundsIdealAt s J w) : HasLogCoordinatesAtCenter A.F s w :=
  ((Cc.see.ops A s J J hs.1 hJ.1 hJ.1 w hw).2.2.2.2.1 h)

theorem boundsIdealAt_self_of_hasLogCoordinatesAtCenter {s : IdealSheaf vk A.K} (hs : A.IsStableIdeal s) {w : A.Point} (hw : w ∈ A.F.tube A.variety) (h : HasLogCoordinatesAtCenter A.F s w) :
    A.BoundsIdealAt s s w :=
  ((Cc.see.ops A s s s hs.1 hs.1 hs.1 w hw).2.2.2.2.2 h).1

theorem equivalentAt_of_isCenterOnModel_iff {s s' : IdealSheaf vk A.K} (hs : A.IsStableIdeal s) (hs' : A.IsStableIdeal s') {w : A.Point} (hw : w ∈ A.F.tube A.variety)
    (h : ∀ R, IsCenterOnModel A.F s w R ↔ IsCenterOnModel A.F s' w R) (hg : HasLogCoordinatesAtCenter A.F s w) : A.EquivalentAt s s' w := by
  have hg' : HasLogCoordinatesAtCenter A.F s' w := (hasLogCoordinatesAtCenter_congr h).1 hg
  exact ⟨(modelBoundsIdealAt_congr s' h).2 (boundsIdealAt_self_of_hasLogCoordinatesAtCenter Cc A hs' hw hg'), (modelBoundsIdealAt_congr s h).1 (boundsIdealAt_self_of_hasLogCoordinatesAtCenter Cc A hs hw hg)⟩
end
end HasPointwisePrincipalizationSuccOfLower
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
