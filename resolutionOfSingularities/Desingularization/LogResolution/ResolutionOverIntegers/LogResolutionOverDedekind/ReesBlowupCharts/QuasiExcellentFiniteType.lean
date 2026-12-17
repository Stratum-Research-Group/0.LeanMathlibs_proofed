import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GRingsOfFiniteType.GRingOfPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GRingsOfFiniteType.RegularAlgOfLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GRingsOfFiniteType.RegularAlgBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GRingsOfFiniteType.CompletionTensorLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GRingsOfFiniteType.PowerSeriesGRingCharZero
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentFields.QuasiExcellentField
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.BlowupChartsAndQuasiExcellence

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GRingBaseChange

theorem finiteTypeIsQuasiExcellentOfFrobeniusFinite : FiniteTypeIsQuasiExcellentOfFrobeniusFinite.{u} :=
  finiteTypeIsQuasiExcellentOfFrobeniusFinite_of_isGRing (finiteTypeIsGRingOfFrobeniusFinite_of_powerSeries isRegularAlgOfLocalization isRegularAlgBaseChange completionEquivCompletionTensorLocalization finiteTypeOverPowerSeriesIsGRingCharZero)

theorem hasFrobeniusFiniteResidueFields_of_charZero (K : Type u) [Field K] [CharZero K] (A : Type u) [CommRing A] [Algebra K A] :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GRingBaseChange.HasFrobeniusFiniteResidueFields A := by
  intro P _ p hp hc
  exfalso
  haveI : CharZero P.ResidueField :=
    charZero_of_injective_algebraMap (algebraMap K P.ResidueField).injective
  exact hp.out.ne_zero (by exact_mod_cast (CharP.cast_eq_zero P.ResidueField p))

theorem isQuasiExcellentCommRing_of_finiteType_complex (A : Type) [CommRing A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] : IsQuasiExcellentCommRing A :=
  finiteTypeIsQuasiExcellentOfFrobeniusFinite ℂ A (GenericRegularityOfFields.isQuasiExcellentCommRing_field_of_charZero ℂ) (hasFrobeniusFiniteResidueFields_of_charZero ℂ ℂ)

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.BlowupChartsAndQuasiExcellence
