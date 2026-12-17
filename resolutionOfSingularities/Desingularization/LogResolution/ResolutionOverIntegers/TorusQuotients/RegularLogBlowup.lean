import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CommonCentersOfLogBlowups
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RegularLogBlowup
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def IsLogBlowup {j : ℕ} (F : EquivariantBoundaryVariety k K j) (V Y : PointSpace k K) : Prop := ∃ mm, IsInvariantMonomialIdeal F V mm ∧ Y = normalizedBlowup V mm

def IsRegularLogBlowup {j : ℕ} (F : EquivariantBoundaryVariety k K j) (V Y : PointSpace k K) : Prop :=
  ∃ mm, IsInvariantMonomialIdeal F V mm ∧ Y = normalizedBlowup V mm ∧ ∀ R ∈ Y, IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R

def DominatesSpace (Y' Y : PointSpace k K) : Prop := ∀ R' ∈ Y', ∃ R ∈ Y, Dominates R' R
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RegularLogBlowup
