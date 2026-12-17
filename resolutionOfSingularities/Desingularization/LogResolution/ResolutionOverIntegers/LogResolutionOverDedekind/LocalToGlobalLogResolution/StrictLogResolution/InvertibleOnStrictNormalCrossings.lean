import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.StrictLogResolutionDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.StrictNormalCrossingsLocus.NonStrictNormalCrossingsLocus
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.SchemeLogResolutionDefs
open AlgebraicGeometry CategoryTheory Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup TopologicalSpace

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.InvertibleOnStrictNormalCrossings

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsReduction.NonStrictNormalCrossingsLocus

def HasLogResolutionByBlowupInvertibleOnStrictNormalCrossings (X : Scheme.{u}) (B : Closeds X) : Prop :=
  ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X), (J.support : Set X) ⊆ B ∧ Desingularization.Blowup.IsBlowupAlongIdealSheaf π J ∧
    IsRegularScheme W ∧ IsStrictNormalCrossingsDivisor (reducedInverseImage π B) ∧
    ∀ x : X, AdmissibleModification.IsStrictNormalCrossingsDivisorAt (Scheme.IdealSheafData.vanishingIdeal B) x → ElkikReduction.IsInvertibleAt J x

def HasLogResolutionInvertibleOnStrictNormalCrossingsOfLocal : Prop :=
  ∀ (X : Scheme.{u}) [IsNoetherian X], CohenStructureAndGRings.IsLocallyQuasiExcellent X → IsReduced X →
    ∀ B : Closeds X, CohenStructureAndGRings.nonRegularLocus X ⊆ B → interior (B : Set X) = ∅ →
      (∀ x ∈ (B : Set X), LocalLogResolution.{u} (X.presheaf.stalk x)) → HasLogResolutionByBlowupInvertibleOnStrictNormalCrossings X B

def VanishingIdealIsInvertibleAtStrictNormalCrossings : Prop :=
  ∀ (X : Scheme.{u}) [IsLocallyNoetherian X] (B : Closeds X) (x : X),
    AdmissibleModification.IsStrictNormalCrossingsDivisorAt (Scheme.IdealSheafData.vanishingIdeal B) x → ElkikReduction.IsInvertibleAt (Scheme.IdealSheafData.vanishingIdeal B) x

def ExistsBlowupRemovingPointInvertibleOff : Prop :=
  ∀ (X : Scheme.{u}) [IsNoetherian X] [IsReduced X] (B : Closeds X), CohenStructureAndGRings.nonRegularLocus X ⊆ B → interior (B : Set X) = ∅ →
    ∀ (J : X.IdealSheafData) (X' : Scheme.{u}) (π : X' ⟶ X), (J.support : Set X) ⊆ B → Desingularization.Blowup.IsBlowupAlongIdealSheaf π J →
      Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((Scheme.IdealSheafData.vanishingIdeal B).comap π) →
    ∀ (Phi Z : Set X), IsClosed Z → Z ⊆ B → Z ⊆ Phi → π.base '' nonStrictNormalCrossingsLocus π B ⊆ Z → (∀ y : X, y ∉ Phi → ElkikReduction.IsInvertibleAt J y) →
    ∀ x : X, x ∈ Z → (∀ y ∈ Z, y ⤳ x → y = x) → LocalLogResolution.{u} (X.presheaf.stalk x) →
      ∃ (K : X.IdealSheafData) (X'' : Scheme.{u}) (π'' : X'' ⟶ X),
        (K.support : Set X) ⊆ B ∧ Desingularization.Blowup.IsBlowupAlongIdealSheaf π'' K ∧
          Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((Scheme.IdealSheafData.vanishingIdeal B).comap π'') ∧
          π''.base '' nonStrictNormalCrossingsLocus π'' B ⊆ Z ∧ x ∉ π''.base '' nonStrictNormalCrossingsLocus π'' B ∧ ∀ y : X, y ∉ Phi → ElkikReduction.IsInvertibleAt K y

def HasStrictLogResolutionOfInvertibleOnStrictNormalCrossings : Prop :=
  ∀ (X : Scheme.{u}) [IsNoetherian X], CohenStructureAndGRings.IsLocallyQuasiExcellent X → ∀ B : Closeds X, HasLogResolutionByBlowupInvertibleOnStrictNormalCrossings X B → HasStrictLogResolutionByBlowup X B

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.InvertibleOnStrictNormalCrossings
