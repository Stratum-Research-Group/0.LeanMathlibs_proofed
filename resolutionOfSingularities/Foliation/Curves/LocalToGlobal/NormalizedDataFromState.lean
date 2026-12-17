import Foliation.Curves.LocalToGlobal.KummerNormalizationRegular
import Foliation.Curves.LocalToGlobal.KummerCoverStateOfData
import Foliation.Curves.LocalToGlobal.EtaleInertiaDerivationFacts
import Foliation.Algebra.UnramifiedOverNormalEtale
import Foliation.Algebra.InertiaFieldCriterion

universe u

namespace Foliation.Curves.LocalToGlobal

theorem existsKummerNormalizedSetting_of_existsPostGluingState (hpost : ExistsPostGluingState.{u}) : ExistsKummerNormalizedSetting.{u} :=
  existsKummerNormalizedSetting_of_existsPostGluingState' hpost kummerIntegralClosureRegular

theorem existsKummerNormalizedSetting_of_kummerVeryGoodDataUnderUnitMultiples_of_modelPointEqOnLcLocus (hVU : KummerVeryGoodDataUnderUnitMultiples.{u}) (hUE : ModelPointEqOnLcLocus.{u}) : ExistsKummerNormalizedSetting.{u} :=
  existsKummerNormalizedSetting_of_existsPostGluingState (existsPostGluingState_of_unitStability_and_ramification hVU hUE inertiaRestrictionSurjective
    essEtaleOverReducedIsReduced Algebra.unramifiedOverNormalIsEssentiallyEtale Algebra.unramifiedIffLeInertiaField)

end Foliation.Curves.LocalToGlobal
