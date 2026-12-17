import Desingularization.LogResolution.ThickLocalUniformization.ParametrizedPointMap
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.ExtensionWithPointLetters
namespace Desingularization.LogResolution.ThickLocalUniformization.TaylorPullback
universe u

theorem existsLetterOfBase : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ExistsLetterOfBase.{u} := by
  intro k g K κ _ _ _ _ _ _ _ _ _ _ _ p _ _ e tay ι₀ _ v v' hv hr n U₀ B A hG hA hs hP hl α hα
  haveI : CharP g p := charP_of_injective_algebraMap (algebraMap k g).injective p
  exact exists_parametrizedPointMap_of_gaussBase tay hv hr B hG hA hs (fun c => (hP c).1) hl α hα

end Desingularization.LogResolution.ThickLocalUniformization.TaylorPullback
