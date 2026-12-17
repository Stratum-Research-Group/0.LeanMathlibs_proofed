import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerPullbackCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.PrependingSteps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.StepExistenceAndUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.PullbackTowers
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.isTowerStep_of_eq {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {s : ℕ} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {I I' : X.V.IdealSheafData} {Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants}
    {D : ℕ} {J K : X.V.IdealSheafData} {A : Σ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {ν : A.2.V ⟶ X.V} (e : I = I')
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.IsTowerStep Tr X I Θ D J K A ν) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.IsTowerStep Tr X I' Θ D J K A ν := by
  subst e
  exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.isBlowupTower_of_eq {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {s0 : ℕ} {X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} {T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0}
    {I I' : X0.V.IdealSheafData} {L : ℕ} {Θ : ℕ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants} {D : ℕ → ℕ} {J K : ∀ j, (T.level j).2.V.IdealSheafData}
    (e : I = I') (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T I L Θ D J K) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T I' L Θ D J K := by
  subst e
  exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.exists_isBlowupTower_comap (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr) (hPull : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SupOnBallsIdealPullback.{u} p) :
    ∀ (L : ℕ) {s0 : ℕ} (X0 X1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0) (f : X1.V ⟶ X0.V), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X0 X1 f →
    ∀ (I : X0.V.IdealSheafData) (Θ : ℕ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (D : ℕ → ℕ) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0)
      (J K : ∀ j, (T.level j).2.V.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T I L Θ D J K →
    ∃ (T1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X1) (J1 K1 : ∀ j, (T1.level j).2.V.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T1 (I.comap f) L Θ D J1 K1
  | 0, _, _, X1, _, _, I, Θ, D, _, _, _, _ =>
    ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.constTower X1, fun _ => ⊤, fun _ => ⊤, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.isBlowupTower_zero _ _ _ _ _ _ _⟩
  | L + 1, s0, X0, X1, f, hf, I, Θ, D, T, J, K, h => by
    have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.IsTowerStep Tr X0 (I.comap (T.toBase 0)) (Θ 0) (D 0) (J 0) (K 0) (T.level 1) (T.ν 0) :=
      h 0 (Nat.succ_pos L)
    obtain ⟨X1', ν1, g, hPb, hg, hst⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.exists_isTowerStep_comap Tr hR hPull hf h0
    obtain ⟨T1', J1', K1', h'⟩ := exists_isBlowupTower_comap Tr hR hPull L (T.level 1).2 X1' g hg (I.comap (T.ν 0))
      (fun j => Θ (j + 1)) (fun j => D (j + 1)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.shift T) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.shiftIdeals T J) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.shiftIdeals T K) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.isBlowupTower_shift h)
    have e1 : (I.comap (T.toBase 0)).comap f = I.comap f :=
      congrArg (fun I' => I'.comap f) (Scheme.IdealSheafData.comap_id I : I.comap (T.toBase 0) = I)
    have e2 : (I.comap (T.ν 0)).comap g = (I.comap f).comap ν1 :=
      (Scheme.IdealSheafData.comap_comp I g (T.ν 0)).symm.trans
        ((congrArg (fun h => I.comap h) hPb.w).trans (Scheme.IdealSheafData.comap_comp I ν1 f))
    exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.cons ⟨_, X1'⟩ ν1 T1', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.consIdeals _ _ _ ((J 0).comap f) J1', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.consIdeals _ _ _ ((K 0).comap f) K1',
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.isBlowupTower_cons (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.isTowerStep_of_eq e1 hst) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.isBlowupTower_of_eq e2 h')⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.isBlowupTower_comap_unique (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr) (hPull : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SupOnBallsIdealPullback.{u} p)
    (hUniq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SupBallIdealUnique.{u} p) :
    ∀ (L : ℕ) {s0 s1 : ℕ} (X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0) (X1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s1) (hs : s1 = s0) (f : X1.V ⟶ X0.V),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.IsWindowDataHomOfEq hs X0 X1 f →
    ∀ (I : X0.V.IdealSheafData) (Θ : ℕ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (D : ℕ → ℕ) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0)
      (J K : ∀ j, (T.level j).2.V.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T I L Θ D J K →
    ∀ (T1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X1) (J1 K1 : ∀ j, (T1.level j).2.V.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T1 (I.comap f) L Θ D J1 K1 →
      ∃ fs : ∀ j : Fin (L + 1), (T1.level j).2.V ⟶ (T.level j).2.V, fs ⟨0, Nat.succ_pos L⟩ = f ∧
        ∀ (j : ℕ) (hj : j < L),
          IsPullback (fs ⟨j + 1, Nat.succ_lt_succ hj⟩) (T1.ν j) (T.ν j) (fs ⟨j, Nat.lt_succ_of_lt hj⟩) ∧
          J1 j = (J j).comap (fs ⟨j, Nat.lt_succ_of_lt hj⟩) ∧ K1 j = (K j).comap (fs ⟨j, Nat.lt_succ_of_lt hj⟩) ∧
          ∀ m : ℕ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.windowColour (Tr _) (Θ j) (T1.level j).2 (J1 j) (T1.ν j) m =
            (fs ⟨j + 1, Nat.succ_lt_succ hj⟩).base ⁻¹' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.windowColour (Tr _) (Θ j) (T.level j).2 (J j) (T.ν j) m
  | 0, _, _, _, _, _, f, _, _, _, _, _, _, _, _, _, _, _, _ =>
    ⟨fun j => match j with
      | ⟨0, _⟩ => f
      | ⟨k + 1, hk⟩ => absurd hk (by omega), rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | L + 1, s0, s1, X0, X1, hs, f, hf, I, Θ, D, T, J, K, h, T1, J1, K1, h1 => by
    have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.IsTowerStep Tr X0 (I.comap (T.toBase 0)) (Θ 0) (D 0) (J 0) (K 0) (T.level 1) (T.ν 0) :=
      h 0 (Nat.succ_pos L)
    have h10 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.IsTowerStep Tr X1 ((I.comap f).comap (T1.toBase 0)) (Θ 0) (D 0) (J1 0) (K1 0) (T1.level 1) (T1.ν 0) :=
      h1 0 (Nat.succ_pos L)
    have e0 : I.comap (T.toBase 0) = I := Scheme.IdealSheafData.comap_id I
    have e10 : (I.comap f).comap (T1.toBase 0) = I.comap f := Scheme.IdealSheafData.comap_id _
    obtain ⟨g, hPb, eJ, eK, hWC, hs', hg⟩ :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.isTowerStep_comap_unique Tr hR hPull hUniq hs hf (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.isTowerStep_of_eq e0 h0) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.isTowerStep_of_eq e10 h10)
    have e2 : (I.comap f).comap (T1.ν 0) = (I.comap (T.ν 0)).comap g :=
      (Scheme.IdealSheafData.comap_comp I (T1.ν 0) f).symm.trans
        ((congrArg (fun h => I.comap h) hPb.w.symm).trans (Scheme.IdealSheafData.comap_comp I g (T.ν 0)))
    have hsh := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.isBlowupTower_of_eq e2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.isBlowupTower_shift h1)
    obtain ⟨fs, hfs0, hfs⟩ := isBlowupTower_comap_unique Tr hR hPull hUniq L (T.level 1).2 (T1.level 1).2 hs' g hg (I.comap (T.ν 0))
      (fun j => Θ (j + 1)) (fun j => D (j + 1)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.shift T) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.shiftIdeals T J) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.shiftIdeals T K) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.isBlowupTower_shift h)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.shift T1) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.shiftIdeals T1 J1) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.shiftIdeals T1 K1) hsh
    subst hfs0
    refine ⟨fun j => match j with
      | ⟨0, _⟩ => f
      | ⟨1, _⟩ => fs ⟨0, Nat.succ_pos L⟩
      | ⟨k + 2, hk⟩ => fs ⟨k + 1, by omega⟩, rfl, ?_⟩
    intro j hj
    rcases j with _ | _ | k
    · exact ⟨hPb, eJ, eK, hWC⟩
    · exact hfs 0 (by omega)
    · exact hfs (k + 1) (by omega)

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.windowTowerBaseChangeExistsUnique_of_supOnBalls (p : ℕ) [Fact p.Prime] (hPull : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SupOnBallsIdealPullback.{u} p) (hUniq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SupBallIdealUnique.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTowerBaseChangeExistsUnique.{u} p := by
  intro Tr hR s0 X0 X1 f hf I L Θ D T J K h
  exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.exists_isBlowupTower_comap Tr hR hPull L X0 X1 f hf I Θ D T J K h,
    fun T1 J1 K1 h1 => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.isBlowupTower_comap_unique Tr hR hPull hUniq L X0 X1 rfl f hf I Θ D T J K h T1 J1 K1 h1⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.PullbackTowers
