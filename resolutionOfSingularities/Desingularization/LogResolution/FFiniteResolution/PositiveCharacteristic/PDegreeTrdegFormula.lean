import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PDegree
import Desingularization.LogResolution.FFiniteResolution.PBasis.PDegreeTranscendenceDegree
namespace Desingularization.LogResolution.FFiniteRings.PDegree
universe u
theorem pDegreeEqTrdegAddPDegree (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : PDegreeEqTrdegAddPDegree k :=
  pDegreeEqTrdegAddPDegree_of_pDegreeAddTrdeg k fun p _ => Desingularization.LogResolution.PBasisDegree.PDegree.pDegreeAddTrdeg p
end Desingularization.LogResolution.FFiniteRings.PDegree
