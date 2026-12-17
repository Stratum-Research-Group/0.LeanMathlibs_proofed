import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.ClosedSubschemeSquare
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.IdealComap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupSmoothBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.Defs
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.LocallyPrincipalDescends : Prop :=
  ∀ (X X' : Scheme.{u}) (g : X' ⟶ X) (I : X.IdealSheafData), Flat g → Surjective g → QuasiCompact g →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (I.comap g) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor I

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.BlowupDescends : Prop :=
  ∀ (X X' Z Z' : Scheme.{u}) [IsLocallyNoetherian X] (π : Z ⟶ X) (π' : Z' ⟶ X') (g : Z' ⟶ Z) (h : X' ⟶ X)
    (I : X.IdealSheafData), IsPullback g π' π h → Flat h → Surjective h → QuasiCompact h →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π' (I.comap h) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π I

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.NormalizedBlowupDescends : Prop :=
  ∀ (X X' W W' : Scheme.{u}) [IsLocallyNoetherian X] (π : W ⟶ X) (π' : W' ⟶ X') (g : W' ⟶ W) (h : X' ⟶ X)
    (I : X.IdealSheafData), IsPullback g π' π h → Smooth h → Surjective h → QuasiCompact h → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme W →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π' (I.comap h) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π I

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.FiniteDescends : Prop :=
  ∀ (A X Y Z : Scheme.{u}) (fst : A ⟶ X) (snd : A ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z), IsPullback fst snd f g →
    Surjective f → Flat f → QuasiCompact f → IsFinite fst → IsFinite g

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.Defs
