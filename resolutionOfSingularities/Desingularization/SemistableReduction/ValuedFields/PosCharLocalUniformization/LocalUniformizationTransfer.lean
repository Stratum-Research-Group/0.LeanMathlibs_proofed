import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.PosCharLocalUniformization
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.MonomialDenominators

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0}

theorem posCharLocalUniformization_of_valued (hg : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω))) : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k :=
  have : IsAlgClosed k := hg.1
  Desingularization.SemistableReduction.RegularModels.InfinitePerfectField.instInfinitePerfectFieldOfIsAlgClosed k

theorem hasLocalUniformizationMonomialDenominators_forall (p : ℕ) [Fact p.Prime] [CharP k p] (hg : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω))) :
    SemistableChartLocalUniformization.LocalUniformizationForAllValuations k Ω w := by
  have := posCharLocalUniformization_of_valued (k := k) hg
  intro K hK
  obtain ⟨n, hn⟩ := LocalUniformization.localUniformization_compose_finite k K hK.1
  exact LocalUniformization.localUniformization_of_compose (ChartExpansion.SemistableModelExistence.semistableModel_exists p hg) (AbhyankarEqualityTransfer.trdeg_eq_rationalRank_add p hg) n (SemistableModelExistence.exists_semistableModel k p n Ω w) K hK hn

theorem isEtaleSemistableChart_refine (hg : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω))) : LocalUniformization.IsToric k Ω w :=
  have := posCharLocalUniformization_of_valued (k := k) hg
  ValuationCharts.ChartConstruction.isToric hg

theorem isEtaleSemistableChart_standardSemistableRing (hg : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω))) :
    LocalUniformization.StandardForm k Ω w ∧ ValuationCharts.IsNormalChart k Ω w ∧ ValuationCharts.IsDualBasis k Ω w :=
  have := posCharLocalUniformization_of_valued (k := k) hg
  ⟨ValuationCharts.ChartConstruction.standard_form hg, ValuationCharts.ChartConstruction.chart_normal hg, ValuationCharts.ChartConstruction.dual hg⟩

theorem hasTranscendenceBasisOfCard_one (hg : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω))) : LocalUniformization.LocalUniformizationOfDimensionOne k Ω w :=
  have := posCharLocalUniformization_of_valued (k := k) hg
  ValuationCharts.ChartConstruction.rank_one hg

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.MonomialDenominators
