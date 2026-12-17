import Desingularization.LogResolution.IsometricExtensions.TaylorMapCharacterization
import Desingularization.LogResolution.IsometricExtensions.DisplacedTaylorRingHom
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.FiberSystems

theorem existsUniqueTaylorMap {p : ℕ} [Fact p.Prime] : ExistsUniqueTaylorMap.{u} p := by
  intro E _ _ _ σ _ _ u hu
  refine ⟨TaylorLevelComponents.taylorRingHom u hu, TaylorLevelComponents.isTaylorMap_taylorRingHom u hu, fun T' hT' => ?_⟩
  exact RingHom.ext fun x => MvPowerSeries.ext fun J => TaylorLevelComponents.coeff_eq_coeff_taylorRingHom_of_isTaylorMap u hu T' hT' x J

theorem ringHomUniqueAndDisplaced {p : ℕ} [Fact p.Prime] : RingHomUniqueAndDisplaced.{u} p := by
  intro E _ _ _ σ _ _ u hu R _ _ φ hφ
  refine ⟨fun φ' c hc hd hum => TaylorLevelComponents.eq_of_norm_sub_le_of_apply_eq u hu φ hφ φ' c hc hd hum,
    fun hR T hT z c hc0 hc hz => ?_⟩
  have := hR
  exact TaylorLevelComponents.exists_ringHom_add_hasSum_taylor φ hφ u T hT z c hc0 hc hz

end Desingularization.LogResolution.FiberSystems
