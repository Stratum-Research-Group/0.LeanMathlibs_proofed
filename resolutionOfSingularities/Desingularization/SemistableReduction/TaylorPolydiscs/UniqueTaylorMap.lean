import Desingularization.SemistableReduction.TaylorPolydiscs.TaylorRingHomIsTaylorMap
import Desingularization.SemistableReduction.TaylorPolydiscs.DisplacedRingHom
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs

theorem existsUniqueTaylorMap {p : ℕ} [Fact p.Prime] : ExistsUniqueTaylorMap.{u} p := by
  intro E _ _ _ σ _ _ u hu
  refine ⟨TaylorMap.taylorRingHom u hu, TaylorMap.isTaylorMap_taylorRingHom u hu, fun T' hT' => ?_⟩
  exact RingHom.ext fun x => MvPowerSeries.ext fun J => TaylorMap.coeff_eq_of_isTaylorMap u hu T' hT' x J

theorem taylorMapUniquenessDisplacement {p : ℕ} [Fact p.Prime] : TaylorMapUniquenessDisplacement.{u} p := by
  intro E _ _ _ σ _ _ u hu R _ _ φ hφ
  refine ⟨fun φ' c hc hd hum => TaylorMap.ringHom_eq_of_norm_sub_le_of_eq_on_basis u hu φ hφ φ' c hc hd hum,
    fun hR T hT z c hc0 hc hz => ?_⟩
  have := hR
  exact TaylorMap.exists_ringHom_map_basis_add φ hφ u T hT z c hc0 hc hz

end Desingularization.SemistableReduction.UniversalPolydiscs
