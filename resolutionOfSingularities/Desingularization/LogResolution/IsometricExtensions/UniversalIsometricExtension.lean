import Desingularization.LogResolution.IsometricExtensions.IsometryExtension
import Desingularization.LogResolution.IsometricExtensions.SmallExtensionEmbedding
namespace Desingularization.LogResolution.FiberSystems

universe u

theorem isometryExtends : IsometryExtends.{u} := Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph.isometryExtends

theorem smallExtensionEmbeds_of_existsIsometricCompleteAlgClosed (hA : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) : SmallExtensionEmbeds.{u} :=
  MaximalIsometricGraph.smallExtensionEmbeds hA

end Desingularization.LogResolution.FiberSystems
