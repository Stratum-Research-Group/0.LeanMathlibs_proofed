import Foliation.Curves.Local.Uniformization.LocalUniformizationAssembly
import Foliation.Curves.Local.Uniformization.ChartGaloisRingRegularFlatOfUnramified
import Foliation.Curves.Local.Uniformization.ChartGaloisRingParameters
import Foliation.Curves.Local.Uniformization.DerivationPreservesChartGaloisField
import Foliation.Curves.Local.Uniformization.GoodDerivationOnChartGaloisRing
import Foliation.Curves.Local.Uniformization.ChartParamValues
import Foliation.Curves.Local.Derivations.LocalTheoryComplete

universe u

namespace Foliation.Curves.Local.Uniformization

theorem forallStandardSetupChartInputs : ForallStandardSetupChartInputs.{u} := by
  intro k Ω _ _ _ _ K F h
  obtain ⟨-, -, -, -, -, -, -, -, -, d1, -, -, -, -, -, -, -, l7, -, -, -, -, -, l10, -⟩ :=
    Derivations.allStatements_of_std K F h
  exact ⟨d1, l7, l10⟩

theorem localUniformizationAfterFiniteGaloisExtension_of_scaledGoodChart_inertia_model (hC4 : ForallScaledGoodChartExists.{u}) (h2 : ForallChartEssEtaleInterHypotheses.{u})
    (hE29 : Algebra.UnramifiedOverNormalIsEssentiallyEtale.{u}) (hE30 : Algebra.UnramifiedIffLeInertiaField.{u})
    (h6 : ForallInertiaActsByRootsOfUnity.{u}) (h4 : ForallGaloisStableNormalModel.{u}) : Statement.RankOne.LocalUniformizationAfterFiniteGaloisExtension.{u} :=
  localUniformizationAfterFiniteGaloisExtension_of_inputs forallStandardSetupChartInputs hC4 h2 (forallChartGaloisRingRegularFlat_of_unramified hE29 hE30) forallChartGaloisRingParamsGenerate forallDerivationMapsToChartGaloisField
    forallGoodDerivationOnChartGaloisRing forallChartParamValuesIndependent h6 h4

end Foliation.Curves.Local.Uniformization
