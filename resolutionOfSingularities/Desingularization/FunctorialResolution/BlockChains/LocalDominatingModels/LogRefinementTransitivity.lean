import Desingularization.SemistableReduction.LocalDominatingModels.LogRefinementTransitivity
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.PointwiseOrderReduction
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
namespace PointwiseOrderReductionInduction
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {s s' : Desingularization.LogRegularModels.IdealSheaf k K} {w : Desingularization.LogRegularModels.SeminormPoint k K}

end

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.gammaRadius_congr (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {s s' : Desingularization.LogRegularModels.IdealSheaf k A.K} {w : A.Point} (I : Desingularization.LogRegularModels.IdealSheaf k A.K) (ν : ℕ)
    (h : ∀ R, IsCenterOnNormalizedBlowup A.F s w R ↔ IsCenterOnNormalizedBlowup A.F s' w R) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius A s I ν w = _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius A s' I ν w := by
  unfold _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius; simp_rw [maxDerivNorm_congr I _ h, ballSup_congr I 1 h]

section
variable (Cc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k)
include Cc

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.isLogRefinement_trans {s s₁ s₂ : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.IsStable s) (h1 : A.IsStable s₁) (h2 : A.IsStable s₂)
    (l1 : IsLogRefinement A.F s s₁) (l2 : IsLogRefinement A.F s₁ s₂) : IsLogRefinement A.F s s₂ := by
  intro w hw R S hR hS
  obtain ⟨T, hT, -⟩ := Cc.cn.ex h1.1 hw
  obtain ⟨d1, g1⟩ := l1 w hw R T hR hT
  obtain ⟨d2, g2⟩ := l2 w hw T S hT hS
  refine ⟨dominates_trans d2 d1, fun hg => ?_⟩
  have hTg := (Cc.lb.good A.pp hs.1 h1.1 hw hR hT hg (g1 hg)).1
  exact Cc.lb.trans A.pp hs.1 hR.1 hg (g1 hg) (g2 hTg)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.isPrincipalAtCenter_of_isLogRefinement {s₁ s₂ E : Desingularization.LogRegularModels.IdealSheaf k A.K} (h1 : A.IsStable s₁) (h2 : A.IsStable s₂) (l : IsLogRefinement A.F s₁ s₂) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) (h : IsPrincipalAtCenterOnBlowup A.F s₁ E w) : IsPrincipalAtCenterOnBlowup A.F s₂ E w := by
  obtain ⟨R, hR, hP⟩ := h
  obtain ⟨S, hS, -⟩ := Cc.cn.ex h2.1 hw
  exact ⟨S, hS, Cc.cn.pr_up h1.1 h2.1 hR.1 hS.1 (l w hw R S hR hS).1 hP⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.boundsMutually_and_isGoodAtCenter_of_isLogRefinement {s s' : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.IsStable s) (hs' : A.IsStable s') (l : IsLogRefinement A.F s s') {w : A.Point}
    (hw : w ∈ A.F.tube A.space) (hg : IsLogRegularAtCenterOnBlowup A.F s w) : A.BoundsMutually s s' w ∧ IsLogRegularAtCenterOnBlowup A.F s' w := by
  obtain ⟨R, hR, hgR⟩ := hg
  obtain ⟨S, hS, -⟩ := Cc.cn.ex hs'.1 hw
  have := Cc.lb.good A.pp hs.1 hs'.1 hw hR hS hgR ((l w hw R S hR hS).2 hgR)
  exact ⟨this.2.1, S, hS, this.1⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.boundsMutually_trans {a b c : Desingularization.LogRegularModels.IdealSheaf k A.K} (ha : A.IsStable a) (hb : A.IsStable b) (hc : A.IsStable c) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) (h1 : A.BoundsMutually a b w) (h2 : A.BoundsMutually b c w) : A.BoundsMutually a c w :=
  ⟨Cc.see.trans A a b c ha hb hc w hw h1.1 h2.1, Cc.see.trans A c b a hc hb ha w hw h2.2 h1.2⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.isGoodAtCenter_of_modelBoundsTaylorNorm {s J : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.IsStable s) (hJ : A.IsStable J) {w : A.Point} (hw : w ∈ A.F.tube A.space)
    (h : A.ModelBoundsTaylorNorm s J w) : IsLogRegularAtCenterOnBlowup A.F s w :=
  ((Cc.see.ops A s J J hs.1 hJ.1 hJ.1 w hw).2.2.2.2.1 h)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.modelBoundsTaylorNorm_self {s : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.IsStable s) {w : A.Point} (hw : w ∈ A.F.tube A.space) (h : IsLogRegularAtCenterOnBlowup A.F s w) :
    A.ModelBoundsTaylorNorm s s w :=
  ((Cc.see.ops A s s s hs.1 hs.1 hs.1 w hw).2.2.2.2.2 h).1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.boundsMutually_of_isModelCenter_iff {s s' : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.IsStable s) (hs' : A.IsStable s') {w : A.Point} (hw : w ∈ A.F.tube A.space)
    (h : ∀ R, IsCenterOnNormalizedBlowup A.F s w R ↔ IsCenterOnNormalizedBlowup A.F s' w R) (hg : IsLogRegularAtCenterOnBlowup A.F s w) : A.BoundsMutually s s' w := by
  have hg' : IsLogRegularAtCenterOnBlowup A.F s' w := (isGoodAtCenter_congr h).1 hg
  exact ⟨(modelBoundsTaylorNorm_congr s' h).2 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.modelBoundsTaylorNorm_self Cc A hs' hw hg'), (modelBoundsTaylorNorm_congr s h).1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.modelBoundsTaylorNorm_self Cc A hs hw hg)⟩
end
end PointwiseOrderReductionInduction
end Desingularization.SemistableReduction.Cubes
