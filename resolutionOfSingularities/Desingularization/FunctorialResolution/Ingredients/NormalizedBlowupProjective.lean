import Desingularization.FunctorialResolution.NormalizedTower.NormalizedBlowupCriteria
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.FunctorialResolution.Ingredients

def NormalizedBlowupIsProjective : Prop :=
  ∀ (S Y : Scheme.{u}) [IsNoetherian S] (π : Y ⟶ S) (K L : S.IdealSheafData) (M : Y.IdealSheafData),
    IsNormalScheme S → IsNowhereDense (K.support : Set S) → IsNormalizedBlowup π K → Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor L →
    (L.comap π * M).map π = L * M.map π

end Desingularization.FunctorialResolution.Ingredients
