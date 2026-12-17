import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.OverBaseConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.DescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.NormalizedBlowupDescent
open AlgebraicGeometry CategoryTheory

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.NormalizedBlowupDescendsToBase (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (sB : ℕ) (Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB) (s : ℕ) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ρ : X.V ⟶ Bs.X.V), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase Bs X ρ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveClosed Bs X ρ →
  ∀ (V' : Scheme.{u}) (ν : V' ⟶ X.V) (K : X.V.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν K → (K.support : Set X.V) ⊆ X.π.support →
    ∃ (JJ : Bs.X.V.IdealSheafData) (Wm : Scheme.{u}) (m : Wm ⟶ Bs.X.V) (ι : V' ⟶ Wm),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup m JJ ∧ (JJ.support : Set Bs.X.V) ⊆ Bs.X.π.support ∧ IsOpenImmersion ι ∧ ι ≫ m = ν ≫ ρ

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.NormalizedBlowupDescent
