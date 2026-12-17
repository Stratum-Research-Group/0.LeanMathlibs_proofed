import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.Charts.StandardForm
import Desingularization.SemistableReduction.ValuedFields.Charts.IntegrallyClosedChart
import Desingularization.SemistableReduction.ValuedFields.Charts.ChartDerivationExtension
import Desingularization.SemistableReduction.ValuedFields.Charts.IntegralElementCharts
import Desingularization.SemistableReduction.ValuedFields.Charts.SeparableDescent
import Desingularization.SemistableReduction.ValuedFields.Charts.HenselizationInvariance
import Desingularization.SemistableReduction.ValuedFields.Charts.ChartDescentAndLift
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.Henselization.HenselLemmaKrasner
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.Charts.HenselianInvariance
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.ValuationCharts Desingularization.SemistableReduction.RegularModels.ValuationCharts.ChartConstruction
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

variable (p : ℕ) [Fact p.Prime] [CharZero k]
include p

theorem isHenselian_invariance_symm (hg : IsAlgClosedNontrivialValued k Ω w) : Desingularization.SemistableReduction.RegularModels.ValuationCharts.IsHenselizationInvariant k Ω w :=
  exists_chart_of_henselization (lifts_etale_local hg) (descends_etale_local hg) (MixedCharacteristic.HenselianCase.Valuations.HenselLemma.isHenselian p (transcendental hg))

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.Charts.HenselianInvariance
