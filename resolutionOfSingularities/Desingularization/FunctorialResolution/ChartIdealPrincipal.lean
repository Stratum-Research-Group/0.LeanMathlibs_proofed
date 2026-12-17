import Desingularization.FunctorialResolution.ChartChainConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ExceptionalGenerator
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution

open AlgebraicGeometry Desingularization.Functorial Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

noncomputable section

attribute [local instance] globalSectionsAlgebra

theorem chart_ideal_principal : SingularIdealPrincipalOnCharts.{u} := by
  intro k _ _ p _ _ j R W w G n n' m₁ m₂ h₁ h₂
  have hQ : IsReesData G.reesData (G.towerIdeal ^ G.idealExponent * singularLocusIdeal R W ^ G.singularExponent)
      (singularLocusIdeal R W) := G.11
  have h := map_centerIdeal_reesChart_eq_span_exceptionalGenerator h₁ h₂ hQ
  rwa [← hQ.1] at h

end

end Desingularization.FunctorialResolution
