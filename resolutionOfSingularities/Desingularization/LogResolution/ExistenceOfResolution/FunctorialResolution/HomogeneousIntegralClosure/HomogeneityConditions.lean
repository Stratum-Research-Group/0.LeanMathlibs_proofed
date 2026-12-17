import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryParameter.PulledBackParameter
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.HomogeneityConditions
open AlgebraicGeometry CategoryTheory

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.IsHomogeneousIdeal {X : Scheme.{u}} (g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X) (I : X.IdealSheafData) : Prop :=
  ∀ U ∈ g.St, I.ideal U ≤ Ideal.span {s | s ∈ I.ideal U ∧ ∃ l : ℤ, s ∈ g.wt U l}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.GradedComponentsOfIntegralAreIntegral : Prop :=
  ∀ (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (𝒜 : ℤ → AddSubgroup S) [GradedRing 𝒜],
    (∀ (r : R) (m : ℤ), ∃ r' : R, algebraMap R S r' = (DirectSum.decompose 𝒜 (algebraMap R S r) m : S)) →
    ∀ s : S, IsIntegral R s → ∀ m : ℤ, IsIntegral R (DirectSum.decompose 𝒜 s m : S)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.HomogeneityConditions
