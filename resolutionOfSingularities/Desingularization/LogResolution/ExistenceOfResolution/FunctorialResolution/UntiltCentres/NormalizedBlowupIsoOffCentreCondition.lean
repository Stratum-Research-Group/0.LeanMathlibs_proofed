import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.NormalizedBlowupIsoOffCentreCondition
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.NormalizedBlowupIsIsoOffCentre : Prop :=
  ∀ (V W : Scheme.{u}) [IsLocallyNoetherian V] (K : V.IdealSheafData) (ν : W ⟶ V), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν K →
    (∀ x : V, IsRegularLocalRing (V.presheaf.stalk x)) → IsIso (ν ∣_ K.support.compl)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.NormalizedBlowupIsoOffCentreCondition
