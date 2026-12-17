import Desingularization.LogResolution.FFiniteResolution.PBasis.RegularityCriterionOfFormallySmooth
import Desingularization.LogResolution.FFiniteResolution.PBasis.FormallySmoothOfPBasis
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

universe u

variable (p : ℕ) [Fact p.Prime]

theorem regularIffKaehlerLocallyGenerated_of_pDegreeAddTrdeg (hFg : PDegreeAddTrdeg.{u} p) : RegularIffKaehlerLocallyGenerated.{u} p :=
  regularIffKaehlerLocallyGenerated_of_formallySmoothOfPBasis p (formallySmoothOfPBasis p) (hasUniquePDegreeOfFrobeniusFinite p) hFg

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents
