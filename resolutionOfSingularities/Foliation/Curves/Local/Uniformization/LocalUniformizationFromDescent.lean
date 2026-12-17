import Foliation.Curves.Local.Uniformization.LocalUniformizationDischarged
import Foliation.Curves.Local.Uniformization.ChartGaloisRingInputsProved
import Foliation.Curves.Local.Uniformization.InertiaOnChartGaloisRing
import Foliation.Curves.Local.Uniformization.GaloisStableNormalModel

universe u

namespace Foliation.Curves.Local.Uniformization

theorem localUniformizationAfterFiniteGaloisExtension_of_scaledGoodChart_unramified (hC4 : ForallScaledGoodChartExists.{u}) (hE29 : Algebra.UnramifiedOverNormalIsEssentiallyEtale.{u})
    (hE30 : Algebra.UnramifiedIffLeInertiaField.{u}) (hComp : Algebra.EssentiallyEtaleTrans.{u}) :
    Statement.RankOne.LocalUniformizationAfterFiniteGaloisExtension.{u} :=
  localUniformizationAfterFiniteGaloisExtension_of_scaledGoodChart_inertia_model hC4 (forallChartEssEtaleInterHypotheses_of_unramified hE29 hComp) hE29 hE30 forallInertiaActsByRootsOfUnity
    (forallGaloisStableNormalModel_of_integralClosureLocalization (forallChartGaloisRingLeIntegralClosureLocalization_of_unramified hE29 hE30 hComp))

end Foliation.Curves.Local.Uniformization
