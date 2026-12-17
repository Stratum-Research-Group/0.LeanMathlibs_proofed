import Desingularization.SemistableReduction.LocalDominatingModels.RoundFrame
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.CubeRoundData
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
namespace PointwiseOrderReductionInduction
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.isModelCenter_iff_of_exists_common (Cc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {s s' : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.IsStable s) (hs' : A.IsStable s') {w : A.Point}
    (hw : w ∈ A.F.tube A.space) {R : Subalgebra k A.K} (h1 : IsCenterOnNormalizedBlowup A.F s w R) (h2 : IsCenterOnNormalizedBlowup A.F s' w R) :
    ∀ R', IsCenterOnNormalizedBlowup A.F s w R' ↔ IsCenterOnNormalizedBlowup A.F s' w R' := by
  intro R'
  constructor
  · intro h
    rwa [(Cc.cn.ex hs.1 hw).unique h h1]
  · intro h
    rwa [(Cc.cn.ex hs'.1 hw).unique h h2]

namespace CubeRoundData
abbrev _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.CubeRoundData.roundFrame {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N ν : ℕ} {I a b : Desingularization.LogRegularModels.IdealSheaf k A.K}
    (M : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.CubeRoundData A B i T N ν I a b) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k :=
  { K := B.K, j := B.j, F := M.C, c := M.c₁, pp := M.round.pp }
end CubeRoundData

section
variable (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (Cc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (h4 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundTubeDescription k) (h7 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundSpacesAgreeAtCommonPoint k)
variable {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N ν : ℕ} {I a b : Desingularization.LogRegularModels.IdealSheaf k A.K}
include L Fm Cc h4 h7

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.gammaRadius_eq_and_exists_common_of_boundsMutually (M0 Ml : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.CubeRoundData A B i T N ν I a b) (hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N) (hI : A.IsStable I) (ha : A.IsStable a)
    (hb : A.IsStable b) {s10 s1l : Desingularization.LogRegularModels.IdealSheaf k A.K} (h10 : A.IsStable s10) (h1l : A.IsStable s1l) (l0 : IsLogRefinement A.F M0.s s10)
    (ll : IsLogRefinement A.F Ml.s s1l)
    (star : ∀ w ∈ A.F.tube A.space, A.BoundsMutually s1l s10 w → ∃ R, IsCenterOnNormalizedBlowup A.F Ml.s₂ w R ∧ IsCenterOnNormalizedBlowup A.F M0.s₂ w R)
    {w : A.Point} (hw : w ∈ A.F.link)
    (hOl : A.ModelBoundsTaylorNorm Ml.s a w ∧ A.ModelBoundsTaylorNorm Ml.s b w ∧ maxDerivNorm A.F Ml.s I (ν + 1) w = ballSup A.F Ml.s I 1 w)
    (heq : A.BoundsMutually Ml.s M0.s w) :
    (A.ModelBoundsTaylorNorm M0.s a w ∧ A.ModelBoundsTaylorNorm M0.s b w ∧ maxDerivNorm A.F M0.s I (ν + 1) w = ballSup A.F M0.s I 1 w) ∧
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius A M0.s₂ I (ν + 1) w = _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius A Ml.s₂ I (ν + 1) w ∧
    ∀ u ∈ B.F.tube B.space, IsRestriction i u w → u.v T = _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius A Ml.s₂ I (ν + 1) w →
      ∃ z ∈ M0.C.X ∩ Ml.C.X, (∃ y ∈ M0.V ∩ Ml.V, Desingularization.LogRegularModels.Dominates z (y.map i)) ∧ u ∈ B.F.tube {z} := by
  have hO0 : A.ModelBoundsTaylorNorm M0.s a w ∧ A.ModelBoundsTaylorNorm M0.s b w ∧ maxDerivNorm A.F M0.s I (ν + 1) w = ballSup A.F M0.s I 1 w := by
    have ev := Cc.see.eqv A Ml.s M0.s I Ml.hs M0.hs hI.1 w hw.1 heq
    refine ⟨Cc.see.trans A _ _ _ M0.hs Ml.hs ha w hw.1 heq.2 hOl.1,
      Cc.see.trans A _ _ _ M0.hs Ml.hs hb w hw.1 heq.2 hOl.2.1, ?_⟩
    rw [ev.1 (ν + 1), ev.2 1 zero_le_one le_rfl]
    exact hOl.2.2
  obtain ⟨hV0, hg0, -, -, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.mem_tube_openSet_and_isGoodAtCenter L Fm Cc h4 M0 hI ha hb hw hO0
  obtain ⟨hVl, hgl, -, -, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.mem_tube_openSet_and_isGoodAtCenter L Fm Cc h4 Ml hI ha hb hw hOl
  have e0 := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.boundsMutually_and_isGoodAtCenter_of_isLogRefinement Cc A M0.hs h10 l0 hw.1 hg0).1
  have el := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.boundsMutually_and_isGoodAtCenter_of_isLogRefinement Cc A Ml.hs h1l ll hw.1 hgl).1
  have e1 : A.BoundsMutually s1l s10 w :=
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.boundsMutually_trans Cc A h1l Ml.hs h10 hw.1 ⟨el.2, el.1⟩ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.boundsMutually_trans Cc A Ml.hs M0.hs h10 hw.1 heq e0)
  obtain ⟨Y, hYl, hY0⟩ := star w hw.1 e1
  have ciff := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.isModelCenter_iff_of_exists_common Cc A M0.hs₂ Ml.hs₂ hw.1 hY0 hYl
  have hgam := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.gammaRadius_congr A I (ν + 1) ciff
  refine ⟨hO0, hgam, fun u hub hr hv => ?_⟩
  obtain ⟨-, hCt0, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.mem_link_and_isOverWall_of_isRestriction L Fm Cc h4 M0 hcube hI ha hb hw hO0 hub hr (hv.trans hgam.symm)
  obtain ⟨-, -, z, hz, hzc⟩ := hCt0
  have hzX : z ∈ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundSpace A B i T M0.s₂ M0.V M0.aG M0.bG M0.cG (ν + 1).factorial := by
    rw [← M0.round.X_eq]
    exact hz
  obtain ⟨-, ⟨y, hy, hd⟩, -⟩ := hzX
  have hyc : w.HasCenter y := hasCenter_of_isRestriction_of_dominates hr hzc hd
  have hyY : y = Y := (Cc.cn.ex M0.hs₂.1 hw.1).unique ⟨M0.rad.op.1 hy, hyc⟩ hY0
  obtain ⟨-, -, y', hy', hy'c⟩ := hVl
  have hy'Y : y' = Y := (Cc.cn.ex Ml.hs₂.1 hw.1).unique ⟨Ml.rad.op.1 hy', hy'c⟩ hYl
  rw [hyY] at hy hd
  rw [hy'Y] at hy'
  have hyV : Y ∈ M0.V ∩ Ml.V := ⟨hy, hy'⟩
  have hnorm : ∀ w' ∈ A.F.tube {Y}, A.idealNorm M0.aG w' * A.idealNorm Ml.bG w' = A.idealNorm Ml.aG w' * A.idealNorm M0.bG w' := by
    intro w' hw'
    obtain ⟨h1, h2, R, hR, hc⟩ := hw'
    rw [Set.mem_singleton_iff] at hR
    subst hR
    have t0 : w' ∈ A.F.tube M0.V := ⟨h1, h2, _, hy, hc⟩
    have tl : w' ∈ A.F.tube Ml.V := ⟨h1, h2, _, hy', hc⟩
    have tX := mem_tube_of_subset_normalizedBlowup M0.rad.op.1 t0
    have ci := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.isModelCenter_iff_of_exists_common Cc A M0.hs₂ Ml.hs₂ tX ⟨M0.rad.op.1 hy, hc⟩ ⟨Ml.rad.op.1 hy', hc⟩
    have g := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.gammaRadius_congr A I (ν + 1) ci
    have q0 := (M0.gam w' t0).2.1
    have ql := (Ml.gam w' tl).2.1
    rw [g] at q0
    rw [← q0, ← ql]
    ring
  have hz' := h7 A B i T N M0.s₂ M0.V _ M0.aG M0.bG M0.cG Ml.s₂ Ml.V _ Ml.aG Ml.bG Ml.cG _ _ hcube M0.rad Ml.rad
    Y hyV (M0.prV Y hy).2.1 (M0.prV Y hy).2.2.1 (Ml.prV Y hy').2.1 (Ml.prV Y hy').2.2.1 hnorm z
    (by rw [← M0.round.X_eq]; exact hz) hd
  refine ⟨z, ⟨hz, by rw [Ml.round.X_eq]; exact hz'⟩, ⟨Y, hyV, hd⟩, hub.1, hub.2.1, z, rfl, hzc⟩
end
end PointwiseOrderReductionInduction
end Desingularization.SemistableReduction.Cubes
