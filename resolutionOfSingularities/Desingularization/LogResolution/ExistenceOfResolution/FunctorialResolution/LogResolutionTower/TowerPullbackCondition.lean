import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerPullbackCondition
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTowerBaseChangeExistsUnique (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr →
  ∀ (s0 : ℕ) (X0 X1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0) (f : X1.V ⟶ X0.V), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X0 X1 f →
  ∀ (I : X0.V.IdealSheafData) (L : ℕ) (Θ : ℕ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (D : ℕ → ℕ) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0)
    (J K : ∀ j, (T.level j).2.V.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T I L Θ D J K →
    (∃ (T1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X1) (J1 K1 : ∀ j, (T1.level j).2.V.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T1 (I.comap f) L Θ D J1 K1) ∧
    ∀ (T1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X1) (J1 K1 : ∀ j, (T1.level j).2.V.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T1 (I.comap f) L Θ D J1 K1 →
      ∃ fs : ∀ j : Fin (L + 1), (T1.level j).2.V ⟶ (T.level j).2.V, fs ⟨0, Nat.succ_pos L⟩ = f ∧
        ∀ (j : ℕ) (hj : j < L),
          IsPullback (fs ⟨j + 1, Nat.succ_lt_succ hj⟩) (T1.ν j) (T.ν j) (fs ⟨j, Nat.lt_succ_of_lt hj⟩) ∧
          J1 j = (J j).comap (fs ⟨j, Nat.lt_succ_of_lt hj⟩) ∧ K1 j = (K j).comap (fs ⟨j, Nat.lt_succ_of_lt hj⟩) ∧
          ∀ m : ℕ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.windowColour (Tr _) (Θ j) (T1.level j).2 (J1 j) (T1.ν j) m =
            (fs ⟨j + 1, Nat.succ_lt_succ hj⟩).base ⁻¹' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.windowColour (Tr _) (Θ j) (T.level j).2 (J j) (T.ν j) m

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerPullbackCondition
