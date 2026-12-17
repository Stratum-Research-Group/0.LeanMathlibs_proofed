import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.LiftSituation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.NormBoundConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.StageMorphisms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.StabilityConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.NormBoundAtStage
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.NormBound
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.norm_bound_of_stability_and_ball_moves (p : ℕ) [Fact p.Prime] (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.TowerStability.{u} p) (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.BallMoveImagePoints.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormBoundAtBallPoints.NormBoundOnTower.{u} p := by
  intro Tr κ Er U x U0 χ M AA gv τ Tl g hx hoi O _ _ _ Vp χ' j' hU φ0 j Jg hL
  obtain ⟨hH, -, -, -, hAA, -, -, hAC, hSF, -, -, -, -, -, -, -, hj, -, hG, -⟩ := hL
  obtain ⟨hN, hpi, hT1, hT2⟩ := hT Tr κ Er U hH
  have hUR := hH.2.2.2.2
  have hTow1 := hUR.2.2.2.2.2.2.1
  have hMorD := hUR.2.2.2.2.2.2.2.2.1
  have hTow2 := hUR.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hχs : χ.IsStrictForRootedSetup Er := hAA.2.1
  have hTl : χ.IsLiftOfSection Er.boundaryFunction Tl := hAA.2.2.1
  refine ⟨fun i hi l hl => ?_, fun i hi l hl => ?_⟩
  · have hπ : (U.T1.level i).2.π = U.X0.π.comap (U.T1.toBase i) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.stage_boundary_eq_comap hTow1 i hi.le
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.norm_bound_at_stage hM Er U.X0 U.e0 hUR.1 hUR.2.2.1 hUR.2.2.2.1 κ.N hN hpi (U.T1.level i).2 (U.T1.toBase i) hπ (U.K1 i)
      (hT1 i hi) χ hχs hoi Tl hTl O Vp hAC hSF j Jg hj hG l hl
  · have hπ2 : (U.T2.level i).2.π = U.firstOpen.π.comap (U.T2.toBase i) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.stage_boundary_eq_comap hTow2 i hi.le
    have hπV1 : U.firstOpen.π = (U.T1.level κ.L).2.π.comap U.ι := hMorD.1.2.1
    have hπL : (U.T1.level κ.L).2.π = U.X0.π.comap (U.T1.toBase κ.L) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.stage_boundary_eq_comap hTow1 κ.L le_rfl
    have hπ : (U.T2.level i).2.π = U.X0.π.comap (U.T2.toBase i ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageToBase U) := by
      rw [hπ2, hπV1, hπL, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, Category.assoc]
    have hl' : l ≫ (U.T2.toBase i ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageToBase U) ≫ U.e0 = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.movedPoint χ Jg (j Tl ^ κ.N) := by
      rw [← hl]
      simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageToBase, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.firstOpenToBase, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.firstTowerToBase, Category.assoc]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.norm_bound_at_stage hM Er U.X0 U.e0 hUR.1 hUR.2.2.1 hUR.2.2.2.1 κ.N hN hpi (U.T2.level i).2 (U.T2.toBase i ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageToBase U) hπ
      (U.K2 i) (hT2 i hi) χ hχs hoi Tl hTl O Vp hAC hSF j Jg hj hG l hl'

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.NormBound
