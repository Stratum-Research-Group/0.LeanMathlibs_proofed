import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
open AlgebraicGeometry

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

class TrivialAlgebraCondition (k K : Type u) : Prop where
  triv : True

instance instTrivialAlgebraCondition (k K : Type u) : TrivialAlgebraCondition k K := ⟨trivial⟩

def IsRealizedByNormalScheme {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ} (F : EquivariantBoundaryVariety k K j) : Prop :=
  ∃ (S : Scheme.{u}) (_ : IsIntegral S) (M : FunctionFieldModel S k K) (Iπ : S.IdealSheafData),
    Desingularization.LogResolution.ExistenceOfResolution.IsNormalScheme S ∧ M.pointSpace = F.X ∧ ∀ x : S, M.idealOfSheaf Iπ (M.point x) = F.π (M.point x)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
