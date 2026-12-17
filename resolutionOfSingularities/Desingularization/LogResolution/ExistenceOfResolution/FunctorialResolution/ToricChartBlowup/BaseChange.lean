import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.Defs
import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.BaseChangeCharZero
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartLayerLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrimeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.BaseChange
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.prime_not_isUnit_and_unramified (p : ℕ) [Fact p.Prime] : ¬ IsUnit (p : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMaximalSpanNatCast (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) p := by
  refine ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.mixedBase_intLocalizationAtPrime.{u} p).1.not_isUnit, ?_⟩
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMaximalSpanNatCast
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.maximalIdeal_intLocalizationAtPrime_eq_span]
  exact IsLocalRing.maximalIdeal.isMaximal _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.base_change_adjoin_toric_chart (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.AdjoinToricChart.{u} p := by
  intro K _ _ _ A r Q e α hT hC Q' hQt hQQ hαQ
  obtain ⟨hpu, hPU⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.prime_not_isUnit_and_unramified.{u} p
  have hTop : IntermediateField.adjoin K (Set.range fun i : Fin 0 =>
      ((Fin.elim0 i : Kˣ) : K)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    simpa using IntermediateField.algebraMap_mem (IntermediateField.adjoin K (Set.range fun i : Fin 0 =>
      ((Fin.elim0 i : Kˣ) : K))) x
  obtain ⟨hCh, hT', -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.toroidalChartBaseChange_of_charZero (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K A p Q e α Fact.out hpu hPU hC hT 0 K
    (Fin.elim0 : Fin 0 → Kˣ) (algebraicIndependent_empty_type)
    hTop
    Q' hQt (fun x hx => by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.fin_append_zero]; exact hQQ hx) (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.fin_append_zero]; exact hαQ)
    e (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.fin_append_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.units_map_algebraMap_self]) (Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) ((A : Set K) ∪ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.monomialSet e Q'))
    (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.coe_mapToExtensionField_self]; rfl)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.fin_append_zero] at hT'
  exact ⟨hCh, hT'⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartBlowup.BaseChange
