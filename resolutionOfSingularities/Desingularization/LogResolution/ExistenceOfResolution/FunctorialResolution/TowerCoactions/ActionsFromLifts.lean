import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.CoactionConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerPullbackCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.CoactionFromHomogeneity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.HomogeneityConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.HomogeneityOfInvariants
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.TorusActionConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.ActionsFromLifts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.IsTowerMap {p : ℕ} [Fact p.Prime] (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) {s0 : ℕ} {X0 X1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} (L : ℕ)
    (Θ : ℕ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0) (J K : ∀ j, (T.level j).2.V.IdealSheafData) (T1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X1)
    (J1 K1 : ∀ j, (T1.level j).2.V.IdealSheafData) (f : X1.V ⟶ X0.V)
    (fs : ∀ j : Fin (L + 1), (T1.level j).2.V ⟶ (T.level j).2.V) : Prop :=
  fs ⟨0, Nat.succ_pos L⟩ = f ∧
    ∀ (j : ℕ) (hj : j < L),
      IsPullback (fs ⟨j + 1, Nat.succ_lt_succ hj⟩) (T1.ν j) (T.ν j) (fs ⟨j, Nat.lt_succ_of_lt hj⟩) ∧
      J1 j = (J j).comap (fs ⟨j, Nat.lt_succ_of_lt hj⟩) ∧ K1 j = (K j).comap (fs ⟨j, Nat.lt_succ_of_lt hj⟩) ∧
      ∀ m : ℕ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.windowColour (Tr _) (Θ j) (T1.level j).2 (J1 j) (T1.ν j) m =
        (fs ⟨j + 1, Nat.succ_lt_succ hj⟩).base ⁻¹' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.windowColour (Tr _) (Θ j) (T.level j).2 (J j) (T.ν j) m

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.ExistsTorusActionOnWindow (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (s0 : ℕ) (X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X0.V), c.IsAdmissible → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.IsHomogeneousOnStrata X0 c →
    (∃ n : ℕ, (∀ x : X0.V, ringKrullDim (X0.V.presheaf.stalk x) ≤ n) ∧ 2 * (n + 1) + 1 ≤ X0.r0) →
    ∃ (X1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0) (pr act : X1.V ⟶ X0.V) (τ : Γ(X1.V, ⊤)ˣ), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.IsTorusActionOf c pr act τ ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X0 X1 pr ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X0 X1 act ∧ ∀ I : X0.V.IdealSheafData, c.IsHomogeneousIdeal I → I.comap act = I.comap pr

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.TowerActionLifts (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr →
  ∀ (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) {Y0 : Scheme.{u}} (q : Er.EE ⟶ Y0) (s0 : ℕ) (X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0) (f : X0.V ⟶ Er.EE)
    (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X0.V), c.IsAdmissible → c.IsWeightedOver Er q f → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.IsHomogeneousOnStrata X0 c →
  ∀ (I : X0.V.IdealSheafData), c.IsHomogeneousIdeal I →
  ∀ (L : ℕ) (Θ : ℕ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (D : ℕ → ℕ) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0) (J K : ∀ j, (T.level j).2.V.IdealSheafData),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T I L Θ D J K →
  ∀ (X1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0) (pr act : X1.V ⟶ X0.V) (τ : Γ(X1.V, ⊤)ˣ), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.IsTorusActionOf c pr act τ →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X0 X1 pr → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X0 X1 act →
  ∀ (T1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X1) (J1 K1 : ∀ j, (T1.level j).2.V.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T1 (I.comap pr) L Θ D J1 K1 →
  ∀ (fa fp : ∀ j : Fin (L + 1), (T1.level j).2.V ⟶ (T.level j).2.V),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.IsTowerMap Tr L Θ T J K T1 J1 K1 act fa → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.IsTowerMap Tr L Θ T J K T1 J1 K1 pr fp →
  ∀ (cs : ∀ k, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction (T.level k).2.V) (j : ℕ) (hj : j < L), cs 0 = c →
    (∀ k ≤ j, (cs k).IsAdmissible ∧ (cs k).IsWeightedOver Er q (T.toBase k ≫ f) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.IsHomogeneousOnStrata (T.level k).2 (cs k)) →
    (∀ k < j, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.IsEquivariant (cs k) (cs (k + 1)) (T.ν k)) →
    ∃ τj : Γ((T1.level j).2.V, ⊤)ˣ,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.IsTorusActionOf (cs j) (fp ⟨j, Nat.lt_succ_of_lt hj⟩) (fa ⟨j, Nat.lt_succ_of_lt hj⟩) τj

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.tower_action_of_pullback_and_lift {p : ℕ} [Fact p.Prime] (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTowerBaseChangeExistsUnique.{u} p) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.ExistsTorusActionOnWindow.{u} p) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.TowerActionLifts.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.TowerAdmitsTorusAction.{u} p := by
  intro Tr hTr Er Y0 q s0 X0 f c hc hcu hcw hroom I hI L Θ D T J K hT cs j hj h0 hg hh
  obtain ⟨X1, pr, act, τ, hact, hmp, hma, hcm⟩ := hG s0 X0 c hc hcw hroom
  have hIe : I.comap act = I.comap pr := hcm I hI
  obtain ⟨⟨T1, J1, K1, hT1⟩, -⟩ := hP Tr hTr s0 X0 X1 act hma I L Θ D T J K hT
  have hT1' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T1 (I.comap pr) L Θ D J1 K1 := hIe ▸ hT1
  obtain ⟨fa, hfa⟩ := (hP Tr hTr s0 X0 X1 act hma I L Θ D T J K hT).2 T1 J1 K1 hT1
  obtain ⟨fp, hfp⟩ := (hP Tr hTr s0 X0 X1 pr hmp I L Θ D T J K hT).2 T1 J1 K1 hT1'
  obtain ⟨τj, hτ⟩ := hL Tr hTr Er q s0 X0 f c hc hcu hcw I hI L Θ D T J K hT X1 pr act τ hact hmp hma T1 J1 K1
    hT1' fa fp hfa hfp cs j hj h0 hg hh
  refine ⟨_, _, _, τj, hτ, ?_⟩
  obtain ⟨-, -, hKa, -⟩ := hfa.2 j hj
  obtain ⟨-, -, hKp, -⟩ := hfp.2 j hj
  exact hKa.symm.trans hKp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.tower_coaction_of_action {p : ℕ} [Fact p.Prime] (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTowerBaseChangeExistsUnique.{u} p) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.NormalizedBlowupCarriesCoaction.{u} p) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.ColoursAreHomogeneous.{u} p)
    (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.ExistsTorusActionOnWindow.{u} p) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.TowerActionLifts.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.CoactionAlongTower.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.tower_coaction_of_homogeneity hN hC (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.centres_homogeneous_of_action (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.tower_action_of_pullback_and_lift hP hG hL) _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.homogeneous_of_invariant)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.ActionsFromLifts
