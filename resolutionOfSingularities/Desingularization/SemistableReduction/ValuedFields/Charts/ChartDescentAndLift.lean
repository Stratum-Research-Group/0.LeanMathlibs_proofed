import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.Charts.StandardForm
import Desingularization.SemistableReduction.ValuedFields.Charts.IntegrallyClosedChart
import Desingularization.SemistableReduction.ValuedFields.Charts.ChartDerivationExtension
import Desingularization.SemistableReduction.ValuedFields.Charts.IntegralElementCharts
import Desingularization.SemistableReduction.ValuedFields.Charts.SeparableDescent
import Desingularization.SemistableReduction.ValuedFields.Charts.HenselizationInvariance
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuationCharts.ChartConstruction
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

theorem chart_normal (hg : IsAlgClosedNontrivialValued k Ω w) : IsNormalChart k Ω w :=
  isIntegrallyClosed_chart (transcendental hg) (exists_standard_form hg)

theorem dual (hg : IsAlgClosedNontrivialValued k Ω w) : IsDualBasis k Ω w :=
  Desingularization.SemistableReduction.RegularModels.ValuationCharts.dual (transcendental hg) (exists_standard_form hg)

theorem exists_lift_chart (hg : IsAlgClosedNontrivialValued k Ω w) : ChartAscent k Ω w :=
  exists_chart_of_valuation_lt_one extension_same (chart_normal hg)

theorem exists_descent (hg : IsAlgClosedNontrivialValued k Ω w) : ChartDescent k Ω w :=
  Desingularization.SemistableReduction.RegularModels.ValuationCharts.exists_descent (descends_minimal hg) (chart_normal hg)

theorem descends_separable (hg : IsAlgClosedNontrivialValued k Ω w) : DescentToStandardChart k Ω w :=
  Desingularization.SemistableReduction.RegularModels.ValuationCharts.descends_separable (exists_descent hg)

theorem lifts_etale_local (hg : IsAlgClosedNontrivialValued k Ω w) : AscentOfLocalUniformization k Ω w :=
  chart_ascends_to_extension (exists_lift_chart hg) (rank_one hg)

theorem descends_etale_local (hg : IsAlgClosedNontrivialValued k Ω w) : DescentOfLocalUniformization k Ω w :=
  chart_descends_of_extension (descends_minimal hg) (rank_one hg)

variable (p : ℕ) [Fact p.Prime] [CharP k p]
include p

theorem invariant_of_henselization (hg : IsAlgClosedNontrivialValued k Ω w) : IsHenselizationInvariant k Ω w :=
  exists_chart_of_henselization (lifts_etale_local hg) (descends_etale_local hg) (ValuedFieldExtensions.AlgebraicallyClosedValuedField.isHenselian_tfae p (transcendental hg))

theorem henselization_invariant (hg : IsAlgClosedNontrivialValued k Ω w) : Desingularization.SemistableReduction.RegularModels.LocalUniformization.IsHenselizationInvariant k Ω w :=
  exists_chart_iff_henselization (lifts_etale_local hg) (descends_etale_local hg) (ValuedFieldExtensions.AlgebraicallyClosedValuedField.isHenselian_tfae p (transcendental hg))

end Desingularization.SemistableReduction.RegularModels.ValuationCharts.ChartConstruction
