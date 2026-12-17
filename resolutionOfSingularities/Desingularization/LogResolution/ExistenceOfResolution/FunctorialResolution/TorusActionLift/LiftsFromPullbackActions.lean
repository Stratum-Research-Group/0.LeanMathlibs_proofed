import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorsorConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TrivialTorsors
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.ActionsFromLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.TorusActionConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.LiftsFromPullbackActions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.actionLiftExists_of (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TrivialTorusTorsorOfAction.{u}) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TrivialTorusTorsorPullback.{u}) (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.PullbackIsAction.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.ActionLiftExists.{u} := by
  intro X X' W W' c c' ν K pr act τ pr' act' νW hc hc' hh hN hK hA hR hp ha
  have hGa := hG c pr act τ hc hA
  have hPa := hP pr τ ν pr' νW hGa hp
  exact ⟨_, hU c c' ν K pr act τ pr' act' νW hc hc' hh hN hK hA hPa hR hp ha⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.isReduced_of_isRegularLocalRing_stalks (V : Scheme.{u}) (h : ∀ x : V, IsRegularLocalRing (V.presheaf.stalk x)) :
    IsReduced V := by
  have hst : ∀ x : V, _root_.IsReduced (V.presheaf.stalk x) := by
    intro x
    haveI := h x
    haveI : IsDomain (V.presheaf.stalk x) := _root_.Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain _
    infer_instance
  exact isReduced_of_isReduced_stalk V

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.tower_lifts_of_actionLiftExists {p : ℕ} [Fact p.Prime] (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.ActionLiftExists.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.TowerActionLifts.{u} p := by
  intro Tr hTr Er Y0 q s0 X0 f c hc hcu hcw I hI L Θ D T J K hT X1 pr act τ hact hmp hma T1 J1 K1 hT1 fa fp hfa hfp
    cs j hj h0 hg hh
  have key : ∀ k (hk : k ≤ j), ∃ τk : Γ((T1.level k).2.V, ⊤)ˣ,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.IsTorusActionOf (cs k) (fp ⟨k, by omega⟩) (fa ⟨k, by omega⟩) τk := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨τ, ?_⟩
      have e1 : fp ⟨0, by omega⟩ = pr := hfp.1
      have e2 : fa ⟨0, by omega⟩ = act := hfa.1
      rw [h0, e1, e2]
      exact hact
    | succ k ih =>
      intro hk
      obtain ⟨τk, hτ⟩ := ih (by omega)
      have hkL : k < L := by omega
      obtain ⟨hPp, -, hKp, -⟩ := hfp.2 k hkL
      obtain ⟨hPa, -, hKa, -⟩ := hfa.2 k hkL
      have hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup (T.ν k) (K k) := (hT k hkL).2.2.2.2.1
      have hR : IsReduced (T1.level (k + 1)).2.V := by
        obtain ⟨-, -, -, -, hreg, -⟩ := (T1.level (k + 1)).2.crs
        exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.isReduced_of_isRegularLocalRing_stalks _ hreg
      exact @hS (T.level k).2.V (T.level (k + 1)).2.V (T1.level k).2.V (T1.level (k + 1)).2.V (cs k) (cs (k + 1)) (T.ν k) (K k)
        (fp ⟨k, by omega⟩) (fa ⟨k, by omega⟩) τk (fp ⟨k + 1, by omega⟩) (fa ⟨k + 1, by omega⟩) (T1.ν k)
        (hg k (by omega)).1 (hg (k + 1) hk).1 (hh k (by omega)) hN (hKa.symm.trans hKp) hτ hR hPp hPa
  exact key j le_rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.tower_lifts_of_torsor_of_pullback_of_lift {p : ℕ} [Fact p.Prime] (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TrivialTorusTorsorOfAction.{u}) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TrivialTorusTorsorPullback.{u}) (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.PullbackIsAction.{u}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.TowerActionLifts.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.tower_lifts_of_actionLiftExists (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.actionLiftExists_of hG hP hU)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.tower_lifts_of_pullbackIsAction {p : ℕ} [Fact p.Prime] (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.PullbackIsAction.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.TowerActionLifts.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.tower_lifts_of_torsor_of_pullback_of_lift _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.trivialTorusTorsor_of_action _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.trivialTorusTorsor_pullback hU

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.LiftsFromPullbackActions
