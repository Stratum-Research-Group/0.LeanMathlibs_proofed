import Desingularization.LogResolution.FFiniteResolution.PBasis.SmallValuationOfResidueLift
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisFractionRing
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

universe u

theorem smallValuationMemPowOfRegularModel {p : ℕ} [Fact p.Prime] : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SmallValuationMemPowOfRegularModel.{u} p :=
  Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.FrobeniusFiniteEssFiniteType.smallValuationMemPowOfRegularModel_of_residueLift (p := p) (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ResiduePIndependence.isPBasisRegularParamsAppendResidueLift (p := p)) (hasUniquePDegreeOfFrobeniusFinite (p := p))

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents
