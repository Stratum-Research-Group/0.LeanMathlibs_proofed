import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.RegularLocalRingLogRegular
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.StrictNormalCrossingsRegular
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisFractionRing
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.DimensionFormula
universe u

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite

theorem regularPointIsGood (k : Type u) [Field k] [Desingularization.LogResolution.FrobeniusFinite k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    RegularPointIsGood.{u} k :=
  regularPointIsGood_of_pDegreeFractionRingRegularLocal k p Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ResiduePIndependence.pDegreeFractionRingRegularLocal (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.hasUniquePDegreeOfFrobeniusFinite p)

theorem sncIffRegularMonomialBoundary_of_pDegreeAddTrdeg (k : Type u) [Field k] [Desingularization.LogResolution.FrobeniusFinite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hPF : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PDegreeAddTrdeg.{u} p) : SncIffRegularMonomialBoundary.{u} k :=
  haveI : Desingularization.LogResolution.FFiniteCharPos k := Desingularization.LogResolution.FFiniteCharPos.of_charP_of_frobeniusFinite k p
  sncIffRegularMonomialBoundary_of_dimensionFormulaAtPoint k p Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ResiduePIndependence.pDegreeFractionRingRegularLocal (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.hasUniquePDegreeOfFrobeniusFinite p)
    (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.frobeniusFiniteOfHasPDegree p) hPF
    (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.dimensionFormulaAtPoint_of_dimensionFormula k (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.subalgebraSpec_properties k) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.dimensionFormula k))

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
