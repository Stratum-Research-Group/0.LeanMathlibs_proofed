import Desingularization.FunctorialResolution.KernelsUnderFlatBaseChange
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution

open AlgebraicGeometry

theorem ker_flat_base_change_qcqs : Desingularization.FunctorialResolution.Ingredients.KernelFlatBaseChangeQcqs.{u} := by
  intro Z Y Y' f _ _ g _
  exact ker_comap_of_flat f g

end Desingularization.FunctorialResolution
