import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.LogRegularCenterRoundedIdeal
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace SliceConditionOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

namespace InductionStepData
variable {A : LocalizedFrame k} {t W : IdealSheaf k A.K} (D : InductionStepData A t W)

abbrev frameWithBallChain : LocalizedFrame k := ⟨D.B'.K, D.B'.j, D.Cf, D.c₁, D.round.pp⟩

abbrev frameWithInitialChain : LocalizedFrame k := ⟨D.B'.K, D.B'.j, D.Cf, D.c₀, D.round.pp⟩

abbrev coordinateIdealOnRounding : IdealSheaf k D.B'.K := pullback D.B'.space (pullbackIdeal D.i' D.B.space (principalIdeal D.lam))

theorem isPrincipalAt_coordinate_of_mem_dominatingSpace (L : CommutativeAlgebraHypotheses k) : ∀ y ∈ D.dominatingSpace, IsPrincipalAt (pullback D.B.space (principalIdeal D.lam)) y := by
  intro y hy
  obtain ⟨R₀, hR₀, hyR₀⟩ := exists_dominates_of_mem_normalizedBlowup hy.1
  have hv := (L.localResolutionHypotheses.nv _ _ D.B.F D.B.space D.s' D.B.F.var D.B.F.inv D.st_s'.1.1 D.st_s'.1.2.1).1
  exact ⟨D.lam, (principalIdeal_isGeneratedByMonomials L D.B hR₀ (isLocalSubalgebra_of_mem L hv hy.1) hyR₀ (D.lam_mono R₀ hR₀)).2⟩

theorem isPrincipalAt_pullbackIdeal_coordinate (L : CommutativeAlgebraHypotheses k) (h4 : RoundTubeProperties k) : ∀ z ∈ D.Cf.X, IsPrincipalAt (pullback D.B'.space (pullbackIdeal D.i' D.B.space (principalIdeal D.lam))) z :=
  (h4 D.B D.B' D.i' D.T D.N' D.s' D.dominatingSpace D.twistedPullbackWeightIdeal D.a D.b D.c D.M 0 D.Cf D.c₀ D.c₁ D.round).2.2.2.2.2.1 (principalIdeal D.lam)
    D.lam_st.1 (D.isPrincipalAt_coordinate_of_mem_dominatingSpace L)

theorem isStable_coordinateIdealOnRounding (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (h4 : RoundTubeProperties k) : D.frameWithBallChain.IsStable D.coordinateIdealOnRounding :=
  (h4 D.B D.B' D.i' D.T D.N' D.s' D.dominatingSpace D.twistedPullbackWeightIdeal D.a D.b D.c D.M 0 D.Cf D.c₀ D.c₁ D.round).2.2.2.1 _
    (D.isStable_pullbackIdeal Fm D.lam_st) (D.isPrincipalAt_pullbackIdeal_coordinate L h4)

theorem exists_dominates_of_mem_roundingTorusVariety : ∀ R' ∈ D.Cf.X, ∃ R ∈ D.B'.space, Dominates R' R := by
  intro R' hR'
  have h := hR'
  rw [D.round.X_eq] at h
  exact exists_dominates_of_mem_normalizedBlowup h.1

theorem isDominatedAt_oneIdeal_and_coordinateIdealOnRounding (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (h4 : RoundTubeProperties k) {u' : D.B'.Point}
    (hu'C : u' ∈ D.Cf.tube D.Cf.X) {zc : Subalgebra k D.B'.K} (hzRI : IsCenterOnBlowup D.B'.F D.roundedIdeal u' zc) (gz : IsLogRegular D.B'.boundaryIdeal zc) :
    D.frameWithBallChain.IsDominatedAt D.frameWithBallChain.oneIdeal D.frameWithBallChain.oneIdeal u' ∧ D.frameWithBallChain.IsDominatedAt D.frameWithBallChain.oneIdeal D.coordinateIdealOnRounding u' := by
  have rt := h4 D.B D.B' D.i' D.T D.N' D.s' D.dominatingSpace D.twistedPullbackWeightIdeal D.a D.b D.c D.M 0 D.Cf D.c₀ D.c₁ D.round
  have hz : zc ∈ D.Cf.X ∧ u'.HasCenterOn zc := ((rt.2.2.2.2.2.2 u' hu'C zc).1).2 hzRI
  have hCone : IsCenterOnBlowup D.Cf D.frameWithBallChain.oneIdeal u' zc := ((rt.2.2.2.2.2.2 u' hu'C zc).2).1 hz
  have lf := Fm.localizationProperties D.B' D.roundedIdeal D.Cf D.c₀ D.round.set.loc
  have locz := L.valuation_point.cen_loc hz.2
  have e : pullback D.Cf.X D.Cf.π zc = D.B'.boundaryIdeal zc := (lf.2.2.2.1 zc locz ⟨zc, hz.1, dominates_refl _⟩).1
  have gd : IsLogRegularAtCenter D.Cf D.frameWithBallChain.oneIdeal u' := ⟨zc, hCone, by unfold IsLogRegular; rw [e]; exact gz⟩
  have q1 := (isStable_oneIdeal C D.frameWithBallChain).1
  have ops := C.see.ops D.frameWithBallChain D.frameWithBallChain.oneIdeal D.frameWithBallChain.oneIdeal D.frameWithBallChain.oneIdeal q1 q1 q1 u' hu'C
  refine ⟨ops.2.2.2.1.2 gd, ?_⟩
  have epp : pullback D.Cf.X D.coordinateIdealOnRounding zc = pullback D.B'.space (pullbackIdeal D.i' D.B.space (principalIdeal D.lam)) zc :=
    L.idls.pull_pull D.B'.F.var D.Cf.var D.exists_dominates_of_mem_roundingTorusVariety locz ⟨zc, hz.1, dominates_refl _⟩
  have pr : IsPrincipalAtCenter D.Cf D.frameWithBallChain.oneIdeal D.coordinateIdealOnRounding u' := ⟨zc, hCone, by unfold IsPrincipalAt; rw [epp]; exact D.isPrincipalAt_pullbackIdeal_coordinate L h4 zc hz.1⟩
  exact C.cn.pr_see D.round.pp q1 (D.isStable_coordinateIdealOnRounding L Fm h4).1 hu'C gd pr
end InductionStepData

end SliceConditionOfLowerCodim
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
