import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.InductionLevelStableIdeals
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

theorem exists_logBlowup_chain_centers (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (ht : A.IsStableIdeal t) (hW : A.IsStableIdeal W) {u : D.B.Point}
    (hu : u ∈ D.B.F.tube D.B.variety) {z : A.Point} (hz : IsRestriction D.i u z) (hrho : A.BallRadiusIsMonomialRoot t W z) (hsee : A.BoundsIdealAt t A.unitIdeal z) :
    ∃ ys y' x3, IsCenterOnModel D.B.F D.s u ys ∧ HasLogCoordinates D.B.boundaryIdeal ys ∧ IsCenterOnModel D.B.F D.s' u y' ∧ HasLogCoordinates D.B.boundaryIdeal y' ∧ Dominates y' ys ∧
      IsCenterOnModel D.B.F D.wallLevelIdealMulRefined u x3 ∧ HasLogCoordinates D.B.boundaryIdeal x3 ∧ Dominates x3 y' ∧ D.B.EquivalentAt D.pulledWallIdeal D.wallLevelIdealMulRefined u ∧
      D.B.EquivalentAt D.pulledCenterIdeal D.s u ∧ D.B.EquivalentAt D.s D.s' u ∧ (∀ x, IsCenterOnModel A.F W z x → Dominates x3 (x.map D.i)) := by
  have hzt : z ∈ A.F.tube A.variety := mem_tube_of_isRestriction Fm D.cube hu hz
  obtain ⟨x, hxW, hzx, hxg, yA, hyA, hxy, -⟩ := hrho
  have hCzx : IsCenterOnModel A.F W z x := ⟨hxW, hzx⟩
  have hCzy : IsCenterOnModel A.F t z yA := ⟨hyA, hasCenter_of_dominates hzx hxy⟩
  have hgt : HasLogCoordinatesAtCenter A.F t z := hasLogCoordinatesAtCenter_of_boundsIdealAt_unitIdeal C ht hzt hsee
  have hgW : HasLogCoordinatesAtCenter A.F W z := ⟨x, hCzx, hxg⟩
  have hpx : IsPrincipalAt (pullback A.variety t) x := (C.cn.dom ht.1 hW.1 hzt hCzy hCzx).1 hxy
  obtain ⟨gt, hgt'⟩ := hpx
  have qsB := (D.isStableIdeal_pulledCenterIdeal Fm ht).1
  have qsW := (D.isStableIdeal_pulledWallIdeal Fm hW).1
  have qs := D.st_s.1
  have qs' := D.st_s'.1
  have qlev := (D.isStableIdeal_levelIdeal C).1
  have qQ := (D.isStableIdeal_wallLevelIdeal Fm C hW).1
  have qQs := (D.isStableIdeal_wallLevelIdealMulRefined Fm C hW).1
  obtain ⟨y, hy⟩ := exists_isCenterOnModel C qsB hu
  obtain ⟨x', hx'⟩ := exists_isCenterOnModel C qsW hu
  have cg1 := Fm.cubeGood A D.B D.i D.ι D.v _ D.cube t ht.1 u hu z hz hgt
  have cg2 := Fm.cubeGood A D.B D.i D.ι D.v _ D.cube W hW.1 u hu z hz hgW
  have goody : HasLogCoordinates D.B.boundaryIdeal y := hasLogCoordinates_of_isCenterOnModel C qsB hu cg1.1 hy
  have goodx' : HasLogCoordinates D.B.boundaryIdeal x' := hasLogCoordinates_of_isCenterOnModel C qsW hu cg2.1 hx'
  obtain ⟨ys, hys⟩ := exists_isCenterOnModel C qs hu
  obtain ⟨y', hy'⟩ := exists_isCenterOnModel C qs' hu
  have r1 := D.lref₁ u hu y ys hy hys
  have lb1 := r1.2 goody
  have g1 := C.lb.good D.B.pp qsB qs hu hy hys goody lb1
  have r2 := D.lref₂ u hu ys y' hys hy'
  have lb2 := r2.2 g1.1
  have g2 := C.lb.good D.B.pp qs qs' hu hys hy' g1.1 lb2
  have lb12 : IsPointOfLogBlowup D.B.boundaryIdeal y y' := C.lb.trans D.B.pp qsB hy.1 goody lb1 lb2
  have hx'x : Dominates x' (x.map D.i) := dominates_map_of_isCube Fm D.cube hu hz hW.1 hCzx hx'
  obtain ⟨Rx, hRx, hxRx⟩ := exists_dominates_of_mem_normalizedBlowup hxW
  obtain ⟨Rx', hRx', hx'Rx'⟩ := exists_dominates_of_mem_normalizedBlowup hx'.1
  obtain ⟨R₁, hR₁, hd₁⟩ := exists_dominates_map_of_isCube D.cube hRx'
  have locx := L.valuation_point.cen_loc hzx
  have locx' := L.valuation_point.cen_loc hx'.2
  have hpx' : pullback D.B.variety D.pulledCenterIdeal x' = span x' {D.i gt} :=
    pullback_pullbackIdeal_eq_span_singleton L D.i A.F.var D.B.F.var hRx locx hxRx hgt' hR₁ hRx' hd₁ locx' hx'Rx' hx'x
  obtain ⟨x'', hx''⟩ := exists_isCenterOnModel C qQ hu
  have prQ := isPrincipalAt_pullback_of_mem_normalizedBlowup L qQ hx''.1
  obtain ⟨prsW'', -⟩ := (C.cn.pr_mul qQ qsW qlev hx''.1).1 prQ
  have d1 : Dominates x'' x' := (C.cn.dom qsW qQ hu hx' hx'').2 prsW''
  have bx' : ∃ R ∈ D.B.variety, Dominates x' R := ⟨Rx', hRx', hx'Rx'⟩
  obtain ⟨p, -, hpMS⟩ := exists_boundaryIdeal_isGeneratedByMonomialsAt L D.B hRx' locx' hx'Rx'
  have hlamMS := principalIdeal_isGeneratedByMonomialsAt L D.B hRx' locx' hx'Rx' (D.lam_mono Rx' hRx')
  obtain ⟨gW, hgW⟩ := exists_isGeneratedByMonomialsAt_of_isPrincipalAt C qsW qsW hx'.1 (isPrincipalAt_pullback_of_mem_normalizedBlowup L qsW hx'.1)
  have hQMS := isGeneratedByMonomialsAt_idealMul L D.B.F.var locx' bx' hgW
    (isGeneratedByMonomialsAt_idealAdd L D.B.F.var locx' bx' (isGeneratedByMonomialsAt_idealPow L D.B.F.var locx' bx' hpMS (Nat.succ_pos D.M₀)) hlamMS)
  have lb3 : IsPointOfLogBlowup D.B.boundaryIdeal x' x'' := isPointOfLogBlowup_of_isGeneratedByMonomialsAt C qsW qQ hu hx' hx'' d1 hQMS
  have prsB'' := C.cn.pr_up qsW qQ hx'.1 hx''.1 d1 ⟨_, hpx'⟩
  have d2 : Dominates x'' y := (C.cn.dom qsB qQ hu hy hx'').2 prsB''
  obtain ⟨x3, hx3⟩ := exists_isCenterOnModel C qQs hu
  have lb4 : IsPointOfLogBlowup D.B.boundaryIdeal x'' x3 := C.lb.base qsB qs' qQ hu hy hy' hx'' hx3 lb12 d2
  have lb5 := C.lb.trans D.B.pp qsW hx'.1 goodx' lb3 lb4
  have g3 := C.lb.good D.B.pp qsW qQs hu hx' hx3 goodx' lb5
  have prQs := isPrincipalAt_pullback_of_mem_normalizedBlowup L qQs hx3.1
  obtain ⟨-, prs'3⟩ := (C.cn.pr_mul qQs qQ qs' hx3.1).1 prQs
  have d3 : Dominates x3 y' := (C.cn.dom qs' qQs hu hy' hx3).2 prs'3
  refine ⟨ys, y', x3, hys, g1.1, hy', g2.1, r2.1, hx3, g3.1, d3, g3.2.1, g1.2.1, g2.2.1, fun x₁ hx₁ => ?_⟩
  rw [isCenterOnModel_unique C hW.1 hzt hx₁ hCzx]
  exact dominates_trans lb5.1 hx'x
end InductionLevelData

end ExistsCubeModelOfBallRadiusOfCodim
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
