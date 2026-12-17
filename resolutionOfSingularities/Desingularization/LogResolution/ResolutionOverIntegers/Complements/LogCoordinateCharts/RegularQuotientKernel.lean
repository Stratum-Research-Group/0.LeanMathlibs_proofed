import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DefiningForms
import Mathlib.RingTheory.RegularLocalRing.Defs
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
universe u

def KerOfRegularQuotientSpannedByParameters : Prop :=
  ∀ (R R' : Type u) [CommRing R] [CommRing R'] [IsRegularLocalRing R] [IsRegularLocalRing R'] (f : R →+* R'),
    Function.Surjective f → ∃ c : ℕ, ∃ g : Fin c → R, Ideal.span (Set.range g) = RingHom.ker f ∧
      ∀ l : Fin c → R, ∑ k, l k * g k ∈ IsLocalRing.maximalIdeal R ^ 2 → ∀ k, l k ∈ IsLocalRing.maximalIdeal R

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
