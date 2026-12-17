import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.GoodChartSpaceFiniteness
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BoundaryLogStratification
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LogStratifiedSpace
universe u
variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem localToricBoundary_of_monomialsCospecialize (hC : MonomialsCospecialize.{u} p) (hF : FaceStrataIrreducible.{u} p) (hK1 : LogBlowupPreservesGoodChartSpace.{u} p) : ChartToricBoundaryLocalProperties.{u} p :=
  have hS := boundaryIsLogStratified_of_monomialsCospecialize p hC hF
  { ordF := ord_boundaryMonoid_mul_div_and_ord_unit_mul p
    fin := components_finite_of_isGoodChartSpace p
    div := div_mem_iff_forall_ord_le p
    gen := boundaryMonoid_generization_of_isGoodChartSpace hS
    face := exists_stratum_face_of_isGoodChartSpace hS
    uniq := stratum_eq_of_components_eq_of_isGoodChartSpace hS
    strata := strata_finite_of_isGoodChartSpace p
    snc := isSncAt_iff_monomialLattice_eq_top_of_isGoodChartSpace hS
    prim := exists_monomialLattice_eq_one_of_isGoodChartSpace hS
    goodSet_normalizedBlowup := isGoodChartSpace_normalizedBlowup_of_isMonomialIdealAt hK1 }

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
