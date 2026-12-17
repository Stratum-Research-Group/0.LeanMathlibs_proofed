import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryParameter.PulledBackParameter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.UnitWeights
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChange
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalQuotient.LocalRingQuotient
universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalQuotient.isLocalRing_quotient_of_le_maximalIdeal {S : Type u} [CommRing S] [IsLocalRing S] {I : Ideal S}
    (hI : I ≤ IsLocalRing.maximalIdeal S) :
    IsLocalRing (S ⧸ I) := by
  have : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.2 (fun h =>
    (IsLocalRing.maximalIdeal.isMaximal S).ne_top (top_le_iff.1 (h ▸ hI)))
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalQuotient.LocalRingQuotient
