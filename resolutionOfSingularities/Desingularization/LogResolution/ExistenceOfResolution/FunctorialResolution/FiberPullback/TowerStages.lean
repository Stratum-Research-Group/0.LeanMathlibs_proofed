import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.PullbackConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerPullbackCondition
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.TowerStages
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

section

variable {s0 : ℕ} {X0 X1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} {g : X1.V ⟶ X0.V} {L : ℕ} {T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0} {T1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X1}
  (fs : ∀ j : Fin (L + 1), (T1.level j).2.V ⟶ (T.level j).2.V) (h0 : fs ⟨0, Nat.succ_pos L⟩ = g)
  (hsq : ∀ (j : ℕ) (hj : j < L),
    IsPullback (fs ⟨j + 1, Nat.succ_lt_succ hj⟩) (T1.ν j) (T.ν j) (fs ⟨j, Nat.lt_succ_of_lt hj⟩))
include h0 hsq

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.tower_stage_isPullback : ∀ (j : ℕ) (hj : j < L + 1), IsPullback (fs ⟨j, hj⟩) (T1.toBase j) (T.toBase j) g := by
  intro j
  induction j with
  | zero =>
    intro hj
    rw [h0]
    show IsPullback g (𝟙 _) (𝟙 _) g
    exact IsPullback.of_vert_isIso ⟨by simp⟩
  | succ j ih =>
    intro hj
    exact (hsq j (by omega)).paste_vert (ih (by omega))

end

section

variable {s0 : ℕ} {X0 X1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} {L : ℕ} {T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0} {T1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X1}
  (fs : ∀ j : Fin (L + 1), (T1.level j).2.V ⟶ (T.level j).2.V)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.eqToHom_stage_comm (m k : ℕ) (hm : m = k) (hk : k < L + 1) (e1 : (T1.level k).2.V = (T1.level m).2.V)
    (e2 : (T.level k).2.V = (T.level m).2.V) :
    eqToHom e1 ≫ fs ⟨m, hm ▸ hk⟩ = fs ⟨k, hk⟩ ≫ eqToHom e2 := by
  subst hm
  simp

end

section

variable {s0 : ℕ} {X0 X1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} {L : ℕ} {T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0} {T1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X1}
  (fs : ∀ j : Fin (L + 1), (T1.level j).2.V ⟶ (T.level j).2.V)
  (hw : ∀ (j : ℕ) (hj : j < L),
    fs ⟨j + 1, Nat.succ_lt_succ hj⟩ ≫ T.ν j = T1.ν j ≫ fs ⟨j, Nat.lt_succ_of_lt hj⟩)
include hw

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.tower_transition_up_comm : ∀ (n j : ℕ) (h : j + n < L + 1),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMapAdd T1 n j ≫ fs ⟨j, by omega⟩ = fs ⟨j + n, h⟩ ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMapAdd T n j := by
  intro n
  induction n with
  | zero => intro j h; simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMapAdd]
  | succ n ih =>
    intro j h
    show (T1.ν (j + n) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMapAdd T1 n j) ≫ fs ⟨j, by omega⟩ =
      fs ⟨j + n + 1, h⟩ ≫ (T.ν (j + n) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMapAdd T n j)
    rw [Category.assoc, ih j (by omega), ← Category.assoc, ← hw (j + n) (by omega), Category.assoc]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.tower_transition_down_comm (k j : ℕ) (h : j ≤ k) (hk : k < L + 1) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMap T1 k j h ≫ fs ⟨j, by omega⟩ = fs ⟨k, hk⟩ ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMap T k j h := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.towerMap
  rw [Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.tower_transition_up_comm fs hw (k - j) j (by omega), ← Category.assoc,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.eqToHom_stage_comm fs (j + (k - j)) k (Nat.add_sub_cancel' h) hk, Category.assoc]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.TowerStages
