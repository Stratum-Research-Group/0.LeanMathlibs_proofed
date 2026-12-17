import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.MaximalIdealGenerators
open scoped BigOperators
open IsLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.MonomialPowerIdeal
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K} [IsLocalRing R]
  [IsNoetherianRing R] {πR : Set K} (C : LogCoordinates R πR) (hS : IsPositiveOrthant C)
include hS

theorem maximalIdealGenerators_inl : (fun i => maximalIdealGenerators C (boundaryEquation_mem_of_isPositiveOrthant C hS) (Sum.inl i)) = (fun i => (⟨C.boundaryEquation i, boundaryEquation_mem_of_isPositiveOrthant C hS i⟩ : R)) := rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.MonomialPowerIdeal
