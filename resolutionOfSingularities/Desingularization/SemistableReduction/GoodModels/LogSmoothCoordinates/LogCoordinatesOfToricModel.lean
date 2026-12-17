import Desingularization.SemistableReduction.GoodModels.KummerBaseChange
import Desingularization.SemistableReduction.GoodModels.LogSmoothCoordinates.LogCoordinatesOfEtaleToricChart

universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero

theorem exists_logCoordinates_of_toricModel : LogCoordinatesOfToricChart.{u} := by
  intro k _ vk O' _ _ _ κ' h0 Ks _ _ A n k' s nr q₀ hq ϖ φ hA hsh hϖ het hc ϖ₁ hϖ₁ S hS hnon
  exact ToricMonomials.exists_logCoordinates_of_etale_toricChart k vk O' κ' h0 Ks A n k' s nr q₀ hq ϖ φ hA hsh hϖ het hc ϖ₁ hϖ₁ S hS hnon

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero
