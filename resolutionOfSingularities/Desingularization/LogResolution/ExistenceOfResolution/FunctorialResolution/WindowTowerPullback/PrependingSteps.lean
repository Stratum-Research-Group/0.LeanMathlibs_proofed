import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.StageSequences
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.PrependingSteps
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.IsWindowDataHomOfEq {s0 s1 : ℕ} (hs : s1 = s0) (X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0) (X1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s1) (f : X1.V ⟶ X0.V) : Prop := by
  subst hs; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X0 X1 f

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.IsTowerStep (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (I : X.V.IdealSheafData) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (D : ℕ)
    (J K : X.V.IdealSheafData) (A : Σ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ν : A.2.V ⟶ X.V) : Prop :=
  0 < D ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsSupOnBallsIdeal X I D J ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsAdmissibleWindowConstants (Tr s) Θ X J ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowIdeal (Tr s) Θ X J K ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν K ∧ A.1 = Θ.s' ∧
    A.2.π = X.π.comap ν ∧ A.2.Tm = X.Tm.comap ν ∧ A.2.r0 = X.r0 ∧ A.2.n = X.n ∧ ν ≫ X.str = A.2.str ∧
    ∀ m : Fin A.1, A.2.B m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.windowColour (Tr s) Θ X J ν m

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.shift {s0 : ℕ} {X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower (T.level 1).2 where
  Xs j := T.Xs (j + 1)
  ν j := match j with
    | 0 => T.ν 1
    | k + 1 => T.ν (k + 2)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.shiftIdeals {s0 : ℕ} {X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0) (J : ∀ j, (T.level j).2.V.IdealSheafData) :
    ∀ j, ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.shift T).level j).2.V.IdealSheafData
  | 0 => J 1
  | k + 1 => J (k + 2)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.shift_rho_zero {s0 : ℕ} {X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.shift T).toBase 0 ≫ T.ν 0 = T.toBase 1 :=
  (Category.id_comp (T.ν 0)).trans (Category.comp_id (T.ν 0)).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.shift_rho_succ {s0 : ℕ} {X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0) :
    ∀ k, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.shift T).toBase (k + 1) ≫ T.ν 0 = T.toBase (k + 2)
  | 0 => (Category.assoc (T.ν 1) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.shift T).toBase 0) (T.ν 0)).trans (congrArg (T.ν 1 ≫ ·) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.shift_rho_zero T))
  | k + 1 => (Category.assoc (T.ν (k + 2)) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.shift T).toBase (k + 1)) (T.ν 0)).trans
      (congrArg (T.ν (k + 2) ≫ ·) (shift_rho_succ T k))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.isBlowupTower_shift {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {s0 : ℕ} {X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} {T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0}
    {I : X0.V.IdealSheafData} {L : ℕ} {Θ : ℕ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants} {D : ℕ → ℕ} {J K : ∀ j, (T.level j).2.V.IdealSheafData}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T I (L + 1) Θ D J K) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.shift T) (I.comap (T.ν 0)) L (fun j => Θ (j + 1)) (fun j => D (j + 1)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.shiftIdeals T J) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.shiftIdeals T K) := by
  intro j hj
  cases j with
  | zero =>
    have h1 := h 1 (by omega)
    have e : (I.comap (T.ν 0)).comap ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.shift T).toBase 0) = I.comap (T.toBase 1) :=
      (Scheme.IdealSheafData.comap_comp I ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.shift T).toBase 0) (T.ν 0)).symm.trans
        (congrArg (fun g => I.comap g) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.shift_rho_zero T))
    rw [e]; exact h1
  | succ k =>
    have h1 := h (k + 2) (by omega)
    have e : (I.comap (T.ν 0)).comap ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.shift T).toBase (k + 1)) = I.comap (T.toBase (k + 2)) :=
      (Scheme.IdealSheafData.comap_comp I ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.shift T).toBase (k + 1)) (T.ν 0)).symm.trans
        (congrArg (fun g => I.comap g) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.shift_rho_succ T k))
    rw [e]; exact h1

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.cons {s0 : ℕ} {X1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} (A : Σ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ν0 : A.2.V ⟶ X1.V) (T' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower A.2) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X1 where
  Xs j := T'.level j
  ν j := match j with
    | 0 => ν0
    | k + 1 => T'.ν k

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.consIdeals {s0 : ℕ} {X1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} (A : Σ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ν0 : A.2.V ⟶ X1.V) (T' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower A.2)
    (J0 : X1.V.IdealSheafData) (J' : ∀ j, (T'.level j).2.V.IdealSheafData) :
    ∀ j, ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.cons A ν0 T').level j).2.V.IdealSheafData
  | 0 => J0
  | k + 1 => J' k

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.cons_rho_succ {s0 : ℕ} {X1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} (A : Σ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ν0 : A.2.V ⟶ X1.V) (T' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower A.2) :
    ∀ k, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.cons A ν0 T').toBase (k + 1) = T'.toBase k ≫ ν0
  | 0 => (Category.comp_id ν0).trans (Category.id_comp ν0).symm
  | k + 1 => (congrArg (T'.ν k ≫ ·) (cons_rho_succ A ν0 T' k)).trans (Category.assoc _ _ _).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.isBlowupTower_cons {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {s0 : ℕ} {X1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} {A : Σ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s}
    {ν0 : A.2.V ⟶ X1.V} {T' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower A.2} {I1 : X1.V.IdealSheafData} {L : ℕ} {Θ : ℕ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants} {D : ℕ → ℕ}
    {J0 K0 : X1.V.IdealSheafData} {J' K' : ∀ j, (T'.level j).2.V.IdealSheafData}
    (h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.IsTowerStep Tr X1 I1 (Θ 0) (D 0) J0 K0 A ν0)
    (h' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T' (I1.comap ν0) L (fun j => Θ (j + 1)) (fun j => D (j + 1)) J' K') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.cons A ν0 T') I1 (L + 1) Θ D (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.consIdeals A ν0 T' J0 J') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.consIdeals A ν0 T' K0 K') := by
  intro j hj
  cases j with
  | zero =>
    have e : I1.comap ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.cons A ν0 T').toBase 0) = I1 := Scheme.IdealSheafData.comap_id I1
    rw [e]; exact h0
  | succ k =>
    have e : I1.comap ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.cons A ν0 T').toBase (k + 1)) = (I1.comap ν0).comap (T'.toBase k) :=
      (congrArg (fun g => I1.comap g) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.cons_rho_succ A ν0 T' k)).trans (Scheme.IdealSheafData.comap_comp I1 _ _)
    rw [e]; exact h' k (by omega)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.constTower {s0 : ℕ} (X1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X1 where
  Xs _ := ⟨s0, X1⟩
  ν j := match j with
    | 0 => 𝟙 _
    | _ + 1 => 𝟙 _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.isBlowupTower_zero (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) {s0 : ℕ} {X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0)
    (I : X0.V.IdealSheafData) (Θ : ℕ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) (D : ℕ → ℕ) (J K : ∀ j, (T.level j).2.V.IdealSheafData) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T I 0 Θ D J K :=
  fun _ hj => absurd hj (Nat.not_lt_zero _)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.PrependingSteps
