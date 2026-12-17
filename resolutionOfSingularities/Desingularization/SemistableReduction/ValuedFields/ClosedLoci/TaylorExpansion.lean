import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.TruncatedTaylorSeries
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.UnitSeriesTerms
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics

theorem exists_taylorExpansion {p : ℕ} [Fact p.Prime] : taylorExpansion.{u} p := by
  intro E _ _ _ σ _ _ u hu
  refine ⟨TaylorExpansionUniqueness.truncation u hu, TaylorExpansionUniqueness.isTaylorSeries_truncation u hu, fun T' hT' => ?_⟩
  exact RingHom.ext fun x => MvPowerSeries.ext fun J => TaylorExpansionUniqueness.coeff_eq_coeff_truncation_of_isTaylorSeries u hu T' hT' x J

theorem unitSeries_eq {p : ℕ} [Fact p.Prime] : unitSubgroup.{u} p := by
  intro E _ _ _ σ _ _ u hu R _ _ φ hφ
  refine ⟨fun φ' c hc hd hum => TaylorExpansionUniqueness.unitSeries_one u hu φ hφ φ' c hc hd hum,
    fun hR T hT z c hc0 hc hz => ?_⟩
  have := hR
  exact TaylorExpansionUniqueness.exists_ringHom_add_hasSum_unitSeries φ hφ u T hT z c hc0 hc hz

end Desingularization.SemistableReduction.RegularModels.HullDynamics
