import Desingularization.FunctorialResolution.ChartChainConditions
import Desingularization.FunctorialResolution.FormalTubes.HahnNorm.Basic
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.ValuativeIdealBounds

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.FormalTubes.HahnNorm

variable {κ : Type u} [Field κ]

theorem norm_eq_one_of_isUnit {x : HahnRing κ} (hx : IsUnit x) : hahnNorm x = 1 :=
  isUnit_iff_hahnNorm_eq_one.mp hx

end Desingularization.FunctorialResolution.ValuativeIdealBounds
