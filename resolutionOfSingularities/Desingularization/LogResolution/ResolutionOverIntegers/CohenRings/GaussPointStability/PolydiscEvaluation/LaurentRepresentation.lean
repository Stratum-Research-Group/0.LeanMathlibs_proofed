import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.TeichmullerUnitPow
open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion
universe u

theorem existsLaurentRepresentation {k : Type u} [CommRing k] [IsLocalRing k] (hEv : ExistsEvalAtPolydiscPoint k) (hR : ChartRingLeLaurentSubalgebra k) : ExistsLaurentRepresentation k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e₀ mt s₀ t₀ φ₀ hB hAC hCy F₀ N l X' hbase P hP S
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have hRS := hR K K' p O V κ red e₀ mt s₀ t₀ φ₀ hB hAC hCy F₀ N l X' hbase P hP S
  have hEvS := fun q hq ξ hξ hΦ =>
    hEv K K' p O V κ red e₀ mt s₀ t₀ φ₀ hB hAC hCy F₀ N l X' hbase P hP S q hq ξ hξ hΦ
  have hex := fun a (ha : a ∈ S.chartRing) => exists_laurentPowerSeries_eval_eq hCy hN S hP hRS hEvS a ha
  choose G hG using hex
  classical
  refine ⟨fun a => if ha : a ∈ S.chartRing then G a ha else 0, ?_⟩
  intro a ha hL q hq ξ hξ hΦ e he
  simp only [dif_pos ha]
  exact hG a ha hL q hq ξ hξ hΦ e he

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
