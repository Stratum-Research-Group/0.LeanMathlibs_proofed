import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
open AlgebraicGeometry CategoryTheory TensorProduct

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.QuasiExcellentResolution

def nonRegularLocus (X : Scheme.{u}) : Set X := {x | ¬ IsRegularLocalRing (X.presheaf.stalk x)}

def IsRegularRing (R : Type u) [CommRing R] : Prop :=
  IsNoetherianRing R ∧ ∀ (P : Ideal R) [P.IsPrime], IsRegularLocalRing (Localization.AtPrime P)

def IsGeometricallyRegular (k : Type u) [Field k] (B : Type u) [CommRing B] [Algebra k B] : Prop :=
  ∀ (L : Type u) [Field L] [Algebra k L] [FiniteDimensional k L], IsRegularRing (L ⊗[k] B)

theorem nonRegularLocus_eq_compl_regularLocus (X : Scheme.{u}) : nonRegularLocus X = (Desingularization.LogResolution.ExistenceOfResolution.regularLocus X)ᶜ := rfl

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.QuasiExcellentResolution
