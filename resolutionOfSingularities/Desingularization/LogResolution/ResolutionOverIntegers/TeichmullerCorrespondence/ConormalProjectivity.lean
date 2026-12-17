import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.WeightedHomogeneousPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

def IsRegularRingOfSncChart (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (A : Subalgebra Λ K) (π : IdealSheaf Λ K),
    IsNormalAffineChart A → (∀ R ∈ spec A, IsStrictNormalCrossingsPrincipal π R) → IsRegularRing A

def ConormalOfRegularQuotientProjective : Prop :=
  ∀ (R : Type u) [CommRing R] (I : Ideal R), IsRegularRing R → IsRegularRing (R ⧸ I) →
    Module.Projective (R ⧸ I) I.Cotangent

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
