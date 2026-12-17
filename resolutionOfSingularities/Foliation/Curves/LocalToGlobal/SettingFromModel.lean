import Foliation.Curves.LocalToGlobal.SettingStageAssembly
import Foliation.Curves.LocalToGlobal.ModelGeometryStage

universe u

namespace Foliation.Curves.LocalToGlobal

theorem existsSettingForValuation_of_claims (hB1 : ExistsKummerNormalizedSetting.{u}) (hH : ExistsStrictHenselizationInAlgClosure.{u}) (hC4 : Local.Uniformization.ForallScaledGoodChartExists.{u})
    (hND : ExistsNonzeroDerivation.{u}) (hB2 : StdSettingChoiceLemmas.{u}) : ExistsSettingForValuation.{u} :=
  existsSettingForValuation_of_inputs existsChartGeneratorData hB1 hH hC4 hND hB2

end Foliation.Curves.LocalToGlobal
