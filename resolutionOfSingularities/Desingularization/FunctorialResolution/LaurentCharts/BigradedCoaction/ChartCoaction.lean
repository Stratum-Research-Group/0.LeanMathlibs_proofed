import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FittingValueAtArcs
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.TorusGradedCharts
import Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.AwayCoaction
import Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.DivisorReesCoaction
import Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.HomogeneousOfWeight
import Desingularization.FunctorialResolution.NormalizedChartConditions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.SmoothPairIndependence.CoactionStableIdeals
namespace Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.ChartCoaction
universe u

section

open AddMonoidAlgebra

noncomputable section

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ} (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hQ : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGradedModuleFamily Q) (D : Fin r)
variable {c c' : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1)) {n₁ n₂ : Fin r → ℤ}
  (h₁ : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight c n₁) (h₂ : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight c' n₂)

include h₁ h₂ in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorReesCoaction_centre_mul : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorReesCoaction Q hQ D (Q.generator hc * Q.generator hc') = single ((n₁ D, 0) + (n₂ D, 0)) (Q.generator hc * Q.generator hc') := by
  rw [map_mul, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorReesCoaction_el Q hQ D hc h₁, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorReesCoaction_el Q hQ D hc' h₂, single_mul_single]

def _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.chartCoaction : Q.Chart hc hc' →+* AddMonoidAlgebra (Q.Chart hc hc') (ℤ × ℤ) :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.awayCoaction (R := Q.Chart hc hc') (Q.generator hc * Q.generator hc') (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorReesCoaction Q hQ D) _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorReesCoaction_centre_mul Q hQ D hc hc' h₁ h₂)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.chartCoaction_isTorusCoaction : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.IsTorusCoaction (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.chartCoaction Q hQ D hc hc' h₁ h₂) :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.awayCoaction_isCoaction _ _ _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorReesCoaction_isTorusCoaction Q hQ D)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.chartCoaction_algebraMap_rees (f : Q.bigradedAlgebra) : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.chartCoaction Q hQ D hc hc' h₁ h₂ (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') f) =
    mapRingHom (ℤ × ℤ) (algebraMap Q.bigradedAlgebra (Q.Chart hc hc')) (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorReesCoaction Q hQ D f) :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.awayCoaction_algebraMap _ _ _ _ f

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.chartCoaction_algebraMap_base (a : A) : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.chartCoaction Q hQ D hc hc' h₁ h₂ (algebraMap A (Q.Chart hc hc') a) =
    single 0 (algebraMap A (Q.Chart hc hc') a) := by
  rw [IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart hc hc'), _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.chartCoaction_algebraMap_rees, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorReesCoaction_algebraMap, mapRingHom_single]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.chartCoaction_invSelf : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.chartCoaction Q hQ D hc hc' h₁ h₂ (IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc')) =
    single (-((n₁ D, 0) + (n₂ D, 0))) (IsLocalization.Away.invSelf (S := Q.Chart hc hc') (Q.generator hc * Q.generator hc')) :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.awayCoaction_invSelf _ _ _ _

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.chartCoaction_parameter : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.chartCoaction Q hQ D hc hc' h₁ h₂ (Q.chartParameter hc hc') = single 0 (Q.chartParameter hc hc') := by
  rw [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData.chartParameter, map_mul, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.chartCoaction_invSelf, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.chartCoaction_algebraMap_rees, map_mul, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorReesCoaction_el Q hQ D (Q.piece_step 0 0 hc') h₂, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorReesCoaction_el Q hQ D hc h₁,
    single_mul_single, mapRingHom_single, single_mul_single]
  congr 1
  simp only [Prod.mk_add_mk, Prod.neg_mk, add_zero, neg_zero, Prod.mk_eq_zero]
  exact ⟨by ring, trivial⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.chartCoaction_stabilizes_span_parameter : _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.IsCoactionStable (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.chartCoaction Q hQ D hc hc' h₁ h₂) (Ideal.span {Q.chartParameter hc hc'}) := by
  rw [_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.IsCoactionStable, Ideal.map_span, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.chartCoaction_parameter]
  exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.chartCoaction_stabilizes_chartFittingIdeal (k : Type u) [Field k] [Algebra k A] [Algebra.FiniteType k A] (hFG : Q.bigradedAlgebra.FG) (j : ℕ) :
    _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.IsCoactionStable (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.chartCoaction Q hQ D hc hc' h₁ h₂) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.chartFittingIdeal k Q hc hc' j) :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.fittingIdeal_differentials_stable ((algebraMap A (Q.Chart hc hc')).comp (algebraMap k A)) (Q.chartParameter hc hc') _
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.chartCoaction_isTorusCoaction Q hQ D hc hc' h₁ h₂) (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.chartCoaction_parameter Q hQ D hc hc' h₁ h₂)
    (fun a => by rw [RingHom.comp_apply, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.chartCoaction_algebraMap_base]) j (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.kaehlerDifferential_chart_finite Q hc hc' k hFG)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.chartCoaction_stabilizes_normalizedChartIdeal (k : Type u) [Field k] [Algebra k A] [Algebra.FiniteType k A] (hFG : Q.bigradedAlgebra.FG) :
    _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.IsCoactionStable (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.chartCoaction Q hQ D hc hc' h₁ h₂) (_root_.Desingularization.FunctorialResolution.normalizedChartIdeal k Q hc hc') :=
  _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.isCoactionStable_fittingShape (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.chartCoaction_isTorusCoaction Q hQ D hc hc' h₁ h₂) _ _ (fun j => _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.chartFittingIdeal k Q hc hc' j)
    (fun j => _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.chartFittingIdeal k Q hc hc' (j + 1)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.chartCoaction_stabilizes_span_parameter Q hQ D hc hc' h₁ h₂)
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.chartCoaction_stabilizes_chartFittingIdeal Q hQ D hc hc' h₁ h₂ k hFG 0) (fun j => _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.chartCoaction_stabilizes_chartFittingIdeal Q hQ D hc hc' h₁ h₂ k hFG j)
    (fun j => _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.chartCoaction_stabilizes_chartFittingIdeal Q hQ D hc hc' h₁ h₂ k hFG (j + 1))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.coeff_chartCoaction_mem_normalizedChartIdeal (k : Type u) [Field k] [Algebra k A] [Algebra.FiniteType k A] (hFG : Q.bigradedAlgebra.FG)
    {z : Q.Chart hc hc'} (hz : z ∈ _root_.Desingularization.FunctorialResolution.normalizedChartIdeal k Q hc hc') (g : ℤ × ℤ) :
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.chartCoaction Q hQ D hc hc' h₁ h₂ z).coeff g ∈ _root_.Desingularization.FunctorialResolution.normalizedChartIdeal k Q hc hc' :=
  _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.coeff_mem_of_isCoactionStable (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.chartCoaction_stabilizes_normalizedChartIdeal Q hQ D hc hc' h₁ h₂ k hFG) hz g

end

end

end Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.ChartCoaction
