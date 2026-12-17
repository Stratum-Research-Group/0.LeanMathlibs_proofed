import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.MoveEquivariance
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.OverBaseConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveStableStages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.StageMorphisms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStability.BoundarySupports
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStability.FirstTower
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.StabilityConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStability.SecondTower
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

section
variable {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStability.secondTower_over_closed_equivariant_stable (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowIdealMoveStable.{u} p) (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.OverBaseStableUnderNormalizedBlowup.{u} p) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.MoveStableOfSupNorm.{u} p)
    (hTP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTowerStepProperIsoOffBoundary.{u} p) (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.TwoTowerIdealsMoveStable.{u} p) (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.UntiltIdealNormMultiplicative.{u} p) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.MoveStablePullback.{u} p)
    (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er) (hRu : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr) (hκ : κ.IsAdmissible) (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsTwoTowerConstructionViaJets Tr κ Er U)
    (hN : 1 ≤ κ.N) (hpi : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor U.X0.π)
    (hO1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) U.firstOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageToBase U)) (hC1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) U.firstOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageToBase U))
    (hV1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveEquivariant (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) U.firstOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageToBase U) (𝟙 U.firstOpen.V)) :
    ∀ k ≤ κ.L', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) (U.T2.level k).2 (U.T2.toBase k ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageToBase U) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) (U.T2.level k).2 (U.T2.toBase k ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageToBase U) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveEquivariant (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) (U.T2.level k).2 (U.T2.toBase k ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageToBase U) (𝟙 (U.T2.level k).2.V) ∧
      (k < κ.L' → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBallAndMoveStable (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) (U.T2.level k).2 (U.T2.toBase k ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageToBase U) (U.J2 k) ∧
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBallAndMoveStable (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) (U.T2.level k).2 (U.T2.toBase k ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageToBase U) (U.K2 k)) := by
  have hStage := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.moveStable_twoTowerStages p hK hM hP Tr κ Er U hRu hκ hU hN hpi hO1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hK12, hI2, hT2, -⟩ := hU
  have hI2s : (U.I2.support : Set U.firstOpen.V) ⊆ U.firstOpen.π.support := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStability.support_subset_of_mul hI2 hK12.2.2.1 hK12.2.2.2.1
  have hJK : ∀ k < κ.L', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) (U.T2.level k).2 (U.T2.toBase k ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageToBase U) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) (U.T2.level k).2 (U.T2.toBase k ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageToBase U) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveEquivariant (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) (U.T2.level k).2 (U.T2.toBase k ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageToBase U) (𝟙 (U.T2.level k).2.V) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBallAndMoveStable (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) (U.T2.level k).2 (U.T2.toBase k ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageToBase U) (U.J2 k) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) (U.T2.level (k + 1)).2 (U.T2.toBase (k + 1) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageToBase U) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) (U.T2.level (k + 1)).2 (U.T2.toBase (k + 1) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageToBase U) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveEquivariant (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) (U.T2.level (k + 1)).2 (U.T2.toBase (k + 1) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageToBase U)
        (𝟙 (U.T2.level (k + 1)).2.V) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBallAndMoveStable (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) (U.T2.level k).2 (U.T2.toBase k ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageToBase U) (U.K2 k) := by
    intro k hk hO hC hV
    obtain ⟨hD, hSB, hA, hWI, hNB, -, hπ, -, -, -, hstr, -⟩ := hT2 k hk
    obtain ⟨hPr, hIso⟩ := hTP Tr hRu _ U.firstOpen U.I2 κ.L' κ.Θ2 κ.D2 U.T2 U.J2 U.K2 hT2 k hk
    have hIs : ((U.I2.comap (U.T2.toBase k)).support : Set (U.T2.level k).2.V) ⊆ (U.T2.level k).2.π.support := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.stage_boundary_eq_comap hT2 k hk.le]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStability.support_comap_subset _ hI2s
    have hJ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStability.stable_of_isSupOnBallsIdeal hI (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) (U.T2.level k).2 (U.T2.toBase k ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageToBase U) hO hC hV _ (U.J2 k) (κ.D2 k) hD
      (hStage k hk.le) hIs hSB
    have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStability.stable_step hW hS (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) (Tr _) (hRu _).1 (κ.Θ2 k) (U.T2.level k).2 (U.T2.toBase k ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageToBase U) hO hC hV
      (U.J2 k) (U.K2 k) hJ hA hWI (U.T2.level (k + 1)).2 (U.T2.ν k) hNB hPr hπ hstr hIso
    have e : U.T2.toBase (k + 1) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageToBase U = U.T2.ν k ≫ U.T2.toBase k ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageToBase U := by
      rw [show U.T2.toBase (k + 1) = U.T2.ν k ≫ U.T2.toBase k from rfl, Category.assoc]
    rw [e]
    exact ⟨hJ, h.2.1, h.2.2.1, h.2.2.2, h.1⟩
  have hQ : ∀ k ≤ κ.L', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) (U.T2.level k).2 (U.T2.toBase k ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageToBase U) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) (U.T2.level k).2 (U.T2.toBase k ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageToBase U) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveEquivariant (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) (U.T2.level k).2 (U.T2.toBase k ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageToBase U) (𝟙 (U.T2.level k).2.V) := by
    intro k
    induction k with
    | zero =>
      intro _
      show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) U.firstOpen (𝟙 U.firstOpen.V ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageToBase U) ∧
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) U.firstOpen (𝟙 U.firstOpen.V ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageToBase U) ∧
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveEquivariant (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) U.firstOpen (𝟙 U.firstOpen.V ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageToBase U) (𝟙 U.firstOpen.V)
      rw [Category.id_comp]
      exact ⟨hO1, hC1, hV1⟩
    | succ k ih =>
      intro hk
      obtain ⟨hO, hC, hV⟩ := ih (by omega)
      obtain ⟨-, h1, h2, h3, -⟩ := hJK k (by omega) hO hC hV
      exact ⟨h1, h2, h3⟩
  intro k hk
  obtain ⟨hO, hC, hV⟩ := hQ k hk
  refine ⟨hO, hC, hV, fun hk' => ?_⟩
  obtain ⟨hJ, -, -, -, hK⟩ := hJK k hk' hO hC hV
  exact ⟨hJ, hK⟩

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStability.tower_stable_of (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowIdealMoveStable.{u} p) (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.OverBaseStableUnderNormalizedBlowup.{u} p) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.MoveStableOfSupNorm.{u} p)
    (hPS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.MoveStableComapOfPowerBound.{u} p) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.BaseOverItselfMoveClosed.{u} p) (hTP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTowerStepProperIsoOffBoundary.{u} p) (hSC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.StrictEtaleLogChartsExist.{u} p)
    (hInv : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTowerComapIsEffectiveCartier.{u} p) (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.TwoTowerIdealsMoveStable.{u} p) (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.UntiltIdealNormMultiplicative.{u} p) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.MoveStablePullback.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.TowerStability.{u} p := by
  intro Tr κ Er U hH
  obtain ⟨hRu, hκ, -, -, hU⟩ := hH
  have hN : 1 ≤ κ.N := by have := hκ.2.2.1; omega
  have hpi : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor U.X0.π := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStability.isEffectiveCartier_boundary U.X0
  refine ⟨hN, hpi, ?_, ?_⟩
  · intro i hi
    exact ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStability.firstTower_over_closed_equivariant_stable hW hS hI hPS hB hTP Tr U hRu hU hN hpi i hi.le).2.2.2 hi).2
  · have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStability.firstTower_over_closed_equivariant_stable hW hS hI hPS hB hTP Tr U hRu hU hN hpi κ.L le_rfl
    obtain ⟨hO1, hC1, hV1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStability.firstTower_end_over_base hSC hInv Tr κ Er U hRu hκ hU hN hpi h1.1 h1.2.1 h1.2.2.1
    intro k hk
    exact ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStability.secondTower_over_closed_equivariant_stable hW hS hI hTP hK hM hP Tr U hRu hκ hU hN hpi hO1 hC1 hV1 k hk.le).2.2.2 hk).2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStability.SecondTower
