import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FormalFiberRingEquiv
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.GeometricRegularityRingEquiv
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers

theorem FormalFiber.formalFiberGeometricallyRegularIffOfRingEquiv : FormalFiber.FormalFiberGeometricallyRegularIffOfRingEquiv.{u} :=
  fun _ _ _ _ _ _ _ e Q _ => isGeometricallyRegularFiber_localCompletion_iff_of_ringEquiv e Q

theorem quasiExcellentOfFiniteTypeCompleteDVR_of_frobeniusFinite (hK : FrobeniusFiniteFiniteType.IsQuasiExcellentOfFrobeniusFinite.{u}) (hQ : FormalFiberGeometricallyRegularQuotientIff.{u}) (hG : GeometricallyRegularOfRegularFiberCharZero.{u}) (hJ : FormalFiberRegularOfCharZeroPolynomialDVR.{u})
    (hJ2 : OpenRegularLocusOfFiniteTypeOverCompleteDVR.{u}) : QuasiExcellentOfFiniteTypeCompleteDVR.{u} :=
  FormalFiber.quasiExcellentOfFiniteTypeCompleteDVR_of_formalFiberRingEquiv hK hQ FormalFiber.formalFiberGeometricallyRegularIffOfRingEquiv hG hJ hJ2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers
