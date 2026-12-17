import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.RoundingIdealCenter
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
namespace ExistsCubeModelOfBallRadiusOfCodim
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

namespace InductionLevelData
variable {A : LocalizedFrame vk} {t W : IdealSheaf vk A.K} (D : InductionLevelData A t W)

abbrev withBallChain : LocalizedFrame vk := ⟨D.B'.K, D.B'.j, D.Cf, D.c₁, D.round.pp⟩

abbrev withInitialChain : LocalizedFrame vk := ⟨D.B'.K, D.B'.j, D.Cf, D.c₀, D.round.pp⟩

abbrev pulledCommonCoordinateIdeal : IdealSheaf vk D.B'.K := pullback D.B'.variety (pullbackIdeal D.i' D.B.variety (principalIdeal D.lam))

theorem isPrincipalAt_pullback_commonCoordinate (L : AlgebraicLemmas vk) : ∀ y ∈ D.dominatingModels, IsPrincipalAt (pullback D.B.variety (principalIdeal D.lam)) y := by
  intro y hy
  obtain ⟨R₀, hR₀, hyR₀⟩ := exists_dominates_of_mem_normalizedBlowup hy.1
  have hv := (L.standing_hypotheses.nv _ _ D.B.F D.B.variety D.s' D.B.F.var D.B.F.inv D.st_s'.1.1 D.st_s'.1.2.1).1
  exact ⟨D.lam, (principalIdeal_isGeneratedByMonomialsAt L D.B hR₀ (isLocalSubalgebra_of_mem L hv hy.1) hyR₀ (D.lam_mono R₀ hR₀)).2⟩

theorem isPrincipalAt_pullbackIdeal_commonCoordinate (L : AlgebraicLemmas vk) (h4 : WallBlowupTubeDescription vk) : ∀ z ∈ D.Cf.X, IsPrincipalAt (pullback D.B'.variety (pullbackIdeal D.i' D.B.variety (principalIdeal D.lam))) z :=
  (h4 D.B D.B' D.i' D.T D.N' D.s' D.dominatingModels D.twistedWallIdeal D.a D.b D.c D.M 0 D.Cf D.c₀ D.c₁ D.round).2.2.2.2.2.1 (principalIdeal D.lam)
    D.lam_st.1 (D.isPrincipalAt_pullback_commonCoordinate L)

theorem isStableIdeal_pulledCommonCoordinateIdeal (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (h4 : WallBlowupTubeDescription vk) : D.withBallChain.IsStableIdeal D.pulledCommonCoordinateIdeal :=
  (h4 D.B D.B' D.i' D.T D.N' D.s' D.dominatingModels D.twistedWallIdeal D.a D.b D.c D.M 0 D.Cf D.c₀ D.c₁ D.round).2.2.2.1 _
    (D.isStableIdeal_pullbackIdeal Fm D.lam_st) (D.isPrincipalAt_pullbackIdeal_commonCoordinate L h4)

theorem roundedVariety_dominates_roundedExtension : ∀ R' ∈ D.Cf.X, ∃ R ∈ D.B'.variety, Dominates R' R := by
  intro R' hR'
  have h := hR'
  rw [D.round.X_eq] at h
  exact exists_dominates_of_mem_normalizedBlowup h.1

theorem boundsIdealAt_pulledCommonCoordinateIdeal (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (h4 : WallBlowupTubeDescription vk) {u' : D.B'.Point}
    (hu'C : u' ∈ D.Cf.tube D.Cf.X) {zc : Subalgebra vk.integer D.B'.K} (hzRI : IsCenterOnModel D.B'.F D.roundingIdeal u' zc) (gz : HasLogCoordinates D.B'.boundaryIdeal zc) :
    D.withBallChain.BoundsIdealAt D.withBallChain.unitIdeal D.withBallChain.unitIdeal u' ∧ D.withBallChain.BoundsIdealAt D.withBallChain.unitIdeal D.pulledCommonCoordinateIdeal u' := by
  have rt := h4 D.B D.B' D.i' D.T D.N' D.s' D.dominatingModels D.twistedWallIdeal D.a D.b D.c D.M 0 D.Cf D.c₀ D.c₁ D.round
  have hz : zc ∈ D.Cf.X ∧ u'.HasCenter zc := ((rt.2.2.2.2.2.2 u' hu'C zc).1).2 hzRI
  have hCone : IsCenterOnModel D.Cf D.withBallChain.unitIdeal u' zc := ((rt.2.2.2.2.2.2 u' hu'C zc).2).1 hz
  have lf := Fm.localization_properties D.B' D.roundingIdeal D.Cf D.c₀ D.round.set.loc
  have locz := L.valuation_point.cen_loc hz.2
  have e : pullback D.Cf.X D.Cf.π zc = D.B'.boundaryIdeal zc := (lf.2.2.2.1 zc locz ⟨zc, hz.1, dominates_refl _⟩).1
  have gd : HasLogCoordinatesAtCenter D.Cf D.withBallChain.unitIdeal u' := ⟨zc, hCone, by unfold HasLogCoordinates; rw [e]; exact gz⟩
  have q1 := (isStableIdeal_unitIdeal C D.withBallChain).1
  have ops := C.see.ops D.withBallChain D.withBallChain.unitIdeal D.withBallChain.unitIdeal D.withBallChain.unitIdeal q1 q1 q1 u' hu'C
  refine ⟨ops.2.2.2.1.2 gd, ?_⟩
  have epp : pullback D.Cf.X D.pulledCommonCoordinateIdeal zc = pullback D.B'.variety (pullbackIdeal D.i' D.B.variety (principalIdeal D.lam)) zc :=
    L.idls.pull_pull D.B'.F.var D.Cf.var D.roundedVariety_dominates_roundedExtension locz ⟨zc, hz.1, dominates_refl _⟩
  have pr : IsPrincipalAtCenter D.Cf D.withBallChain.unitIdeal D.pulledCommonCoordinateIdeal u' := ⟨zc, hCone, by unfold IsPrincipalAt; rw [epp]; exact D.isPrincipalAt_pullbackIdeal_commonCoordinate L h4 zc hz.1⟩
  exact C.cn.pr_see D.round.pp q1 (D.isStableIdeal_pulledCommonCoordinateIdeal L Fm h4).1 hu'C gd pr
end InductionLevelData

end ExistsCubeModelOfBallRadiusOfCodim
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
