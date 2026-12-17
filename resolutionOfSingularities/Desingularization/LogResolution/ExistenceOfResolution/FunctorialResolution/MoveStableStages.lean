import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.OverBaseConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowIdealMoves
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.StabilityConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveStableStages
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.moveStable_mul {p : ℕ} [Fact p.Prime] (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.UntiltIdealNormMultiplicative.{u} p) {sB s : ℕ} (Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB)
    (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ρ : X.V ⟶ Bs.X.V) (Ka Kb I2 : X.V.IdealSheafData)
    (hI : ∀ W : X.V.affineOpens, I2.ideal W = Ka.ideal W * Kb.ideal W) (ha : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveStable Bs X ρ Ka)
    (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveStable Bs X ρ Kb) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveStable Bs X ρ I2 := by
  intro O _ _ _ Vp hAC hSF χ L γ hχ χ' L' γ' hχ' j j' hj hj' hmv
  rw [hM X.V Ka Kb I2 hI O Vp hAC hSF χ j hj, hM X.V Ka Kb I2 hI O Vp hAC hSF χ' j' hj',
    ha O Vp hAC hSF χ L γ hχ χ' L' γ' hχ' j j' hj hj' hmv, hb O Vp hAC hSF χ L γ hχ χ' L' γ' hχ' j j' hj hj' hmv]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.moveStable_twoTowerFirstStage (p : ℕ) [Fact p.Prime] (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.TwoTowerIdealsMoveStable.{u} p) (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.UntiltIdealNormMultiplicative.{u} p)
    (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er) (hTr : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr) (hκ : κ.IsAdmissible)
    (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsTwoTowerConstructionViaJets Tr κ Er U) (hN : 1 ≤ κ.N) (hpi : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor U.X0.π)
    (hO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) U.firstOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageToBase U)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveStable (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) U.firstOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageToBase U) U.I2 := by
  obtain ⟨ha, hb⟩ := hK Tr κ Er U hTr hκ hU hN hpi hO
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.moveStable_mul hM _ _ _ U.Ka U.Kb U.I2 hU.2.2.2.2.2.2.2.2.2.2.2.1 ha hb

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.moveStable_twoTowerStages (p : ℕ) [Fact p.Prime] (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.TwoTowerIdealsMoveStable.{u} p) (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.UntiltIdealNormMultiplicative.{u} p) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.MoveStablePullback.{u} p)
    (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er) (hTr : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr) (hκ : κ.IsAdmissible)
    (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsTwoTowerConstructionViaJets Tr κ Er U) (hN : 1 ≤ κ.N) (hpi : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor U.X0.π)
    (hO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) U.firstOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageToBase U)) :
    ∀ j, j ≤ κ.L' → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveStable (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) (U.T2.level j).2 (U.T2.toBase j ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageToBase U) (U.I2.comap (U.T2.toBase j)) := by
  intro j
  induction j with
  | zero =>
    intro _
    have h0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.moveStable_twoTowerFirstStage p hK hM Tr κ Er U hTr hκ hU hN hpi hO
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveStable (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) U.firstOpen (𝟙 U.firstOpen.V ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageToBase U) (U.I2.comap (𝟙 U.firstOpen.V))
    rw [Category.id_comp, Scheme.IdealSheafData.comap_id]
    exact h0
  | succ j ih =>
    intro hj
    have hT := (hU.2.2.2.2.2.2.2.2.2.2.2.2.1 j (by omega)).2.2.2.2.2.2.1
    have h1 := hP 1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageBase U hN hpi) _ (U.T2.level j).2 (U.T2.toBase j ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.firstStageToBase U) _ (U.T2.level (j + 1)).2 (U.T2.ν j) hT
      (U.I2.comap (U.T2.toBase j)) (ih (by omega))
    have e1 : U.T2.toBase (j + 1) = U.T2.ν j ≫ U.T2.toBase j := rfl
    rw [e1, Category.assoc, Scheme.IdealSheafData.comap_comp]
    exact h1

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveStableStages
