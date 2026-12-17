import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.PrincipalSncRegularMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.PrincipalSncOfRegularMonomial
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing

universe u

theorem sncPrincipalIffRegularMonomial_of_isRegularLocalRingOfSnc (k : Type u) [CommRing k] (hReg : IsRegularLocalRingOfSnc k) : SncPrincipalIffRegularMonomial k := by
  intro K _ _ _ X π R hX hR hπ _
  refine ⟨fun h => SncPrincipalIffRegularMonomial.exists_regular_monomial_of_isStrictNormalCrossingsPrincipal hReg X π R hX hR hπ h, ?_⟩
  rintro ⟨_, _, s, x, α, hx, hα, hπR⟩
  exact SncPrincipalIffRegularMonomial.isStrictNormalCrossingsPrincipal_of_regular_monomial π R s x α hx hα hπR

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
