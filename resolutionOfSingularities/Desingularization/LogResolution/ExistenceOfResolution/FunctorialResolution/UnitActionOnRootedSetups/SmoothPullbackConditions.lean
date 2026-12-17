import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.Definitions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.SmoothPullbackConditions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.RootedSetupPullbackAlongSmooth (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (Y : Scheme.{u}) (f : Y ⟶ Er.EE), Smooth f → IsSeparated f → QuasiCompact f →
    ∃ (Er' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (e : Er'.EE ≅ Y), Er'.T' = (e.hom ≫ f).appTop Er.T' ∧
      Er'.w = (e.hom ≫ f).appTop Er.w ∧ Er'.r0 = Er.r0 ∧ Er'.c = Er.c ∧ Er'.I = Er.I.comap (e.hom ≫ f)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.UnitActionSpaceExists (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (q : Er.EE ⟶ E.EE) (t : Er.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOfSameCodim E Er q t → ∃ (Y : Scheme.{u}) (act pr : Y ⟶ Er.EE) (v : Γ(Y, ⊤)),
      Smooth pr ∧ IsSeparated pr ∧ QuasiCompact pr ∧ Smooth act ∧ IsUnit v ∧ act ≫ q = pr ≫ q ∧
      act.appTop Er.T' = v * pr.appTop Er.T' ∧ v ^ Er.r0 * act.appTop Er.w = pr.appTop Er.w ∧
      ∀ (Z : Scheme.{u}) (f g : Z ⟶ Er.EE) (v' : Γ(Z, ⊤)), IsUnit v' → f ≫ q = g ≫ q →
        f.appTop Er.T' = v' * g.appTop Er.T' → v' ^ Er.r0 * f.appTop Er.w = g.appTop Er.w →
        ∃ ρ' : Z ⟶ Y, ρ' ≫ act = f ∧ ρ' ≫ pr = g

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.SmoothPullbackConditions
