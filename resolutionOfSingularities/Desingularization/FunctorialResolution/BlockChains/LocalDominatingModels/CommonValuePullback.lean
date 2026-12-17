import Desingularization.SemistableReduction.LocalDominatingModels.CommonValuePullback
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.LogRegularRoundIdeal
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
namespace ExistsModelOnAnnulusOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

namespace InductionData
variable {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {t W : Desingularization.LogRegularModels.IdealSheaf k A.K} (D : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData A t W)

abbrev _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData.roundFrameBallChain : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k := ⟨D.B'.K, D.B'.j, D.Cf, D.c₁, D.round.pp⟩

abbrev _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData.roundFrameInitialChain : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k := ⟨D.B'.K, D.B'.j, D.Cf, D.c₀, D.round.pp⟩

abbrev _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData.pullbackCommonValueIdeal : Desingularization.LogRegularModels.IdealSheaf k D.B'.K := Desingularization.LogRegularModels.pullback D.B'.space (pullAlong D.i' D.B.space (principalIdeal D.lam))

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData.isPrincipalAt_commonValue_of_mem_centerSpace (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) : ∀ y ∈ D.centerSpace, IsPrincipalAt (Desingularization.LogRegularModels.pullback D.B.space (principalIdeal D.lam)) y := by
  intro y hy
  obtain ⟨R₀, hR₀, hyR₀⟩ := exists_dominates_of_mem_normalizedBlowup hy.1
  have hv := (L.resolutionHypotheses_of_logRegularChartProperties.nv _ _ D.B.F D.B.space D.s' D.B.F.var D.B.F.inv D.st_s'.1.1 D.st_s'.1.2.1).1
  exact ⟨D.lam, (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isMonomialGenerators_principalIdeal_of_mem_monomials L D.B hR₀ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isLocalSubalgebra_of_mem L hv hy.1) hyR₀ (D.lam_mono R₀ hR₀)).2⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData.isPrincipalAt_pullAlong_commonValue_of_mem_resultFrame (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (h4 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundTubeDescription k) : ∀ z ∈ D.Cf.X, IsPrincipalAt (Desingularization.LogRegularModels.pullback D.B'.space (pullAlong D.i' D.B.space (principalIdeal D.lam))) z :=
  (h4 D.B D.B' D.i' D.T D.N' D.s' D.centerSpace D.weightedIdeal D.a D.b D.c D.M 0 D.Cf D.c₀ D.c₁ D.round).2.2.2.2.2.1 (principalIdeal D.lam)
    D.lam_st.1 (D.isPrincipalAt_commonValue_of_mem_centerSpace L)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData.isStable_pullbackCommonValueIdeal (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (h4 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundTubeDescription k) : D.roundFrameBallChain.IsStable D.pullbackCommonValueIdeal :=
  (h4 D.B D.B' D.i' D.T D.N' D.s' D.centerSpace D.weightedIdeal D.a D.b D.c D.M 0 D.Cf D.c₀ D.c₁ D.round).2.2.2.1 _
    (D.isStable_pullAlong Fm D.lam_st) (D.isPrincipalAt_pullAlong_commonValue_of_mem_resultFrame L h4)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData.resultFrame_dominates_roundFrame : ∀ R' ∈ D.Cf.X, ∃ R ∈ D.B'.space, Desingularization.LogRegularModels.Dominates R' R := by
  intro R' hR'
  have h := hR'
  rw [D.round.X_eq] at h
  exact exists_dominates_of_mem_normalizedBlowup h.1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData.modelBoundsTaylorNorm_of_isLogRegular (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (h4 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundTubeDescription k) {u' : D.B'.Point}
    (hu'C : u' ∈ D.Cf.tube D.Cf.X) {zc : Subalgebra k D.B'.K} (hzRI : IsCenterOnNormalizedBlowup D.B'.F D.roundIdeal u' zc) (gz : Desingularization.LogRegularModels.IsLogRegular D.B'.uniformizerIdeal zc) :
    D.roundFrameBallChain.ModelBoundsTaylorNorm D.roundFrameBallChain.unitIdeal D.roundFrameBallChain.unitIdeal u' ∧ D.roundFrameBallChain.ModelBoundsTaylorNorm D.roundFrameBallChain.unitIdeal D.pullbackCommonValueIdeal u' := by
  have rt := h4 D.B D.B' D.i' D.T D.N' D.s' D.centerSpace D.weightedIdeal D.a D.b D.c D.M 0 D.Cf D.c₀ D.c₁ D.round
  have hz : zc ∈ D.Cf.X ∧ u'.HasCenter zc := ((rt.2.2.2.2.2.2 u' hu'C zc).1).2 hzRI
  have hCone : IsCenterOnNormalizedBlowup D.Cf D.roundFrameBallChain.unitIdeal u' zc := ((rt.2.2.2.2.2.2 u' hu'C zc).2).1 hz
  have lf := Fm.localizationProperties D.B' D.roundIdeal D.Cf D.c₀ D.round.set.loc
  have locz := L.valuation_point.cen_loc hz.2
  have e : Desingularization.LogRegularModels.pullback D.Cf.X D.Cf.π zc = D.B'.uniformizerIdeal zc := (lf.2.2.2.1 zc locz ⟨zc, hz.1, dominates_refl _⟩).1
  have gd : IsLogRegularAtCenterOnBlowup D.Cf D.roundFrameBallChain.unitIdeal u' := ⟨zc, hCone, by unfold Desingularization.LogRegularModels.IsLogRegular; rw [e]; exact gz⟩
  have q1 := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_unitIdeal C D.roundFrameBallChain).1
  have ops := C.see.ops D.roundFrameBallChain D.roundFrameBallChain.unitIdeal D.roundFrameBallChain.unitIdeal D.roundFrameBallChain.unitIdeal q1 q1 q1 u' hu'C
  refine ⟨ops.2.2.2.1.2 gd, ?_⟩
  have epp : Desingularization.LogRegularModels.pullback D.Cf.X D.pullbackCommonValueIdeal zc = Desingularization.LogRegularModels.pullback D.B'.space (pullAlong D.i' D.B.space (principalIdeal D.lam)) zc :=
    L.idls.pull_pull D.B'.F.var D.Cf.var D.resultFrame_dominates_roundFrame locz ⟨zc, hz.1, dominates_refl _⟩
  have pr : IsPrincipalAtCenterOnBlowup D.Cf D.roundFrameBallChain.unitIdeal D.pullbackCommonValueIdeal u' := ⟨zc, hCone, by unfold IsPrincipalAt; rw [epp]; exact D.isPrincipalAt_pullAlong_commonValue_of_mem_resultFrame L h4 zc hz.1⟩
  exact C.cn.pr_see D.round.pp q1 (D.isStable_pullbackCommonValueIdeal L Fm h4).1 hu'C gd pr
end InductionData

end ExistsModelOnAnnulusOfLowerCodim
end Desingularization.SemistableReduction.Cubes
