import Desingularization.FunctorialResolution.Composition.ComposedIdealPullback
import Desingularization.FunctorialResolution.Composition.DensityUnderComposition
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.Composition

theorem normalizedBlowup_comp_of_pullback_finite (hK : ComposedIdealPullback.{u}) (hF : CompositionFinite.{u}) : Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupComp.{u} := by
  exact normalizedBlowup_comp_of (effectiveCartier_of_composedIdealPullback hK) hF composition_dense

end Desingularization.FunctorialResolution.Composition
