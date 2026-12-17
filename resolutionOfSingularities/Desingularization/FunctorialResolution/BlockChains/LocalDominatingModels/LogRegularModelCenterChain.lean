import Desingularization.SemistableReduction.LocalDominatingModels.LogRegularModelCenterChain
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.AnnulusInductionStability
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
namespace ExistsModelOnAnnulusOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

namespace InductionData
variable {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {t W : Desingularization.LogRegularModels.IdealSheaf k A.K} (D : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData A t W)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData.exists_isLogRegular_isModelCenter_chain (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (ht : A.IsStable t) (hW : A.IsStable W) {u : D.B.Point}
    (hu : u ∈ D.B.F.tube D.B.space) {z : A.Point} (hz : IsRestriction D.i u z) (hrho : A.HasTaylorRadiusFormula t W z) (hsee : A.ModelBoundsTaylorNorm t A.unitIdeal z) :
    ∃ ys y' x3, IsCenterOnNormalizedBlowup D.B.F D.s u ys ∧ Desingularization.LogRegularModels.IsLogRegular D.B.uniformizerIdeal ys ∧ IsCenterOnNormalizedBlowup D.B.F D.s' u y' ∧ Desingularization.LogRegularModels.IsLogRegular D.B.uniformizerIdeal y' ∧ Desingularization.LogRegularModels.Dominates y' ys ∧
      IsCenterOnNormalizedBlowup D.B.F D.wallLevelCenterIdeal u x3 ∧ Desingularization.LogRegularModels.IsLogRegular D.B.uniformizerIdeal x3 ∧ Desingularization.LogRegularModels.Dominates x3 y' ∧ D.B.BoundsMutually D.pullbackOfW D.wallLevelCenterIdeal u ∧
      D.B.BoundsMutually D.pullbackOfT D.s u ∧ D.B.BoundsMutually D.s D.s' u ∧ (∀ x, IsCenterOnNormalizedBlowup A.F W z x → Desingularization.LogRegularModels.Dominates x3 (x.map D.i)) := by
  have hzt : z ∈ A.F.tube A.space := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.mem_tube_of_isRestriction Fm D.cube hu hz
  obtain ⟨x, hxW, hzx, hxg, yA, hyA, hxy, -⟩ := hrho
  have hCzx : IsCenterOnNormalizedBlowup A.F W z x := ⟨hxW, hzx⟩
  have hCzy : IsCenterOnNormalizedBlowup A.F t z yA := ⟨hyA, hasCenter_of_dominates hzx hxy⟩
  have hgt : IsLogRegularAtCenterOnBlowup A.F t z := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isGoodAtCenter_of_modelBoundsTaylorNorm_unitIdeal C ht hzt hsee
  have hgW : IsLogRegularAtCenterOnBlowup A.F W z := ⟨x, hCzx, hxg⟩
  have hpx : IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space t) x := (C.cn.dom ht.1 hW.1 hzt hCzy hCzx).1 hxy
  obtain ⟨gt, hgt'⟩ := hpx
  have qsB := (D.isStable_pullbackOfT Fm ht).1
  have qsW := (D.isStable_pullbackOfW Fm hW).1
  have qs := D.st_s.1
  have qs' := D.st_s'.1
  have qlev := (D.isStable_levelIdeal C).1
  have qQ := (D.isStable_wallLevelIdeal Fm C hW).1
  have qQs := (D.isStable_wallLevelCenterIdeal Fm C hW).1
  obtain ⟨y, hy⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.exists_isModelCenter C qsB hu
  obtain ⟨x', hx'⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.exists_isModelCenter C qsW hu
  have cg1 := Fm.cubeGood A D.B D.i D.ι D.v _ D.cube t ht.1 u hu z hz hgt
  have cg2 := Fm.cubeGood A D.B D.i D.ι D.v _ D.cube W hW.1 u hu z hz hgW
  have goody : Desingularization.LogRegularModels.IsLogRegular D.B.uniformizerIdeal y := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isLogRegular_of_isGoodAtCenter C qsB hu cg1.1 hy
  have goodx' : Desingularization.LogRegularModels.IsLogRegular D.B.uniformizerIdeal x' := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isLogRegular_of_isGoodAtCenter C qsW hu cg2.1 hx'
  obtain ⟨ys, hys⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.exists_isModelCenter C qs hu
  obtain ⟨y', hy'⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.exists_isModelCenter C qs' hu
  have r1 := D.lref₁ u hu y ys hy hys
  have lb1 := r1.2 goody
  have g1 := C.lb.good D.B.pp qsB qs hu hy hys goody lb1
  have r2 := D.lref₂ u hu ys y' hys hy'
  have lb2 := r2.2 g1.1
  have g2 := C.lb.good D.B.pp qs qs' hu hys hy' g1.1 lb2
  have lb12 : IsLogBlowupPoint D.B.uniformizerIdeal y y' := C.lb.trans D.B.pp qsB hy.1 goody lb1 lb2
  have hx'x : Desingularization.LogRegularModels.Dominates x' (x.map D.i) := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.dominates_map_of_isCube Fm D.cube hu hz hW.1 hCzx hx'
  obtain ⟨Rx, hRx, hxRx⟩ := exists_dominates_of_mem_normalizedBlowup hxW
  obtain ⟨Rx', hRx', hx'Rx'⟩ := exists_dominates_of_mem_normalizedBlowup hx'.1
  obtain ⟨R₁, hR₁, hd₁⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.exists_dominates_map_of_isCube D.cube hRx'
  have locx := L.valuation_point.cen_loc hzx
  have locx' := L.valuation_point.cen_loc hx'.2
  have hpx' : Desingularization.LogRegularModels.pullback D.B.space D.pullbackOfT x' = Desingularization.LogRegularModels.spanIn x' {D.i gt} :=
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.pullback_pullAlong_eq_spanIn_singleton L D.i A.F.var D.B.F.var hRx locx hxRx hgt' hR₁ hRx' hd₁ locx' hx'Rx' hx'x
  obtain ⟨x'', hx''⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.exists_isModelCenter C qQ hu
  have prQ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isPrincipalAt_of_mem_normalizedBlowup L qQ hx''.1
  obtain ⟨prsW'', -⟩ := (C.cn.pr_mul qQ qsW qlev hx''.1).1 prQ
  have d1 : Desingularization.LogRegularModels.Dominates x'' x' := (C.cn.dom qsW qQ hu hx' hx'').2 prsW''
  have bx' : ∃ R ∈ D.B.space, Desingularization.LogRegularModels.Dominates x' R := ⟨Rx', hRx', hx'Rx'⟩
  obtain ⟨p, -, hpMS⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.exists_isMonomialGenerators_boundaryIdeal L D.B hRx' locx' hx'Rx'
  have hlamMS := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isMonomialGenerators_principalIdeal_of_mem_monomials L D.B hRx' locx' hx'Rx' (D.lam_mono Rx' hRx')
  obtain ⟨gW, hgW⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.exists_isMonomialGenerators_singleton_of_isPrincipalAt C qsW qsW hx'.1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isPrincipalAt_of_mem_normalizedBlowup L qsW hx'.1)
  have hQMS := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isMonomialGenerators_mulIdeal L D.B.F.var locx' bx' hgW
    (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isMonomialGenerators_addIdeal L D.B.F.var locx' bx' (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isMonomialGenerators_powIdeal L D.B.F.var locx' bx' hpMS (Nat.succ_pos D.M₀)) hlamMS)
  have lb3 : IsLogBlowupPoint D.B.uniformizerIdeal x' x'' := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isLogBlowupPoint_of_isMonomialGenerators C qsW qQ hu hx' hx'' d1 hQMS
  have prsB'' := C.cn.pr_up qsW qQ hx'.1 hx''.1 d1 ⟨_, hpx'⟩
  have d2 : Desingularization.LogRegularModels.Dominates x'' y := (C.cn.dom qsB qQ hu hy hx'').2 prsB''
  obtain ⟨x3, hx3⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.exists_isModelCenter C qQs hu
  have lb4 : IsLogBlowupPoint D.B.uniformizerIdeal x'' x3 := C.lb.base qsB qs' qQ hu hy hy' hx'' hx3 lb12 d2
  have lb5 := C.lb.trans D.B.pp qsW hx'.1 goodx' lb3 lb4
  have g3 := C.lb.good D.B.pp qsW qQs hu hx' hx3 goodx' lb5
  have prQs := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isPrincipalAt_of_mem_normalizedBlowup L qQs hx3.1
  obtain ⟨-, prs'3⟩ := (C.cn.pr_mul qQs qQ qs' hx3.1).1 prQs
  have d3 : Desingularization.LogRegularModels.Dominates x3 y' := (C.cn.dom qs' qQs hu hy' hx3).2 prs'3
  refine ⟨ys, y', x3, hys, g1.1, hy', g2.1, r2.1, hx3, g3.1, d3, g3.2.1, g1.2.1, g2.2.1, fun x₁ hx₁ => ?_⟩
  rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isModelCenter_unique C hW.1 hzt hx₁ hCzx]
  exact dominates_trans lb5.1 hx'x
end InductionData

end ExistsModelOnAnnulusOfLowerCodim
end Desingularization.SemistableReduction.Cubes
