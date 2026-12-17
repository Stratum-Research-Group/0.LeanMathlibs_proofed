import LargeCharacteristic.CharZero.MonicSystemAnyField
import LargeCharacteristic.CharZero.ReductionLemma
import LargeCharacteristic.CharZero.SaturatedField

noncomputable section

universe u

open scoped ENNReal

namespace LargeCharacteristic.CharZero

open LargeCharacteristic.MonicSystem

section ExtendVar

variable {N : ℕ} {σ ι : Type*} {k : Type u} [Fintype σ] [Field k] [CharZero k]
  (F : MonicSystem (MvPowerSeries σ k) ι)
variable [Finite ι] [NeZero N] (g : Gauge N) (hg : GoodLarge g) (hσ : Fintype.card σ ≤ N)
include hg hσ

theorem MonicSystem.inv_extendVar (hσ₁ : Fintype.card σ + 1 ≤ N) :
    (F.map (LargeCharacteristic.extendVar σ k).toRingHom).inv g = F.inv g := by
  apply le_antisymm
  · refine le_iInf₂ fun c v => le_iInf fun h => ?_
    obtain ⟨v', -, hw, -, h'⟩ := LargeCharacteristic.MonicSystem.transport_admissible_extendVar F h
    refine ((F.map (LargeCharacteristic.extendVar σ k).toRingHom).inv_le g h').trans ?_
    rw [hw, transport_psi_option_zero g hσ₁]
  · obtain ⟨Ω, _, _, ⟨j⟩, hΩ⟩ := CharZero.exists_isSaturatedField k
    have hσ' : Fintype.card (Option σ) ≤ N := by rw [Fintype.card_option]; exact hσ₁
    have h₁ := LargeCharacteristic.CharZero.MonicSystem.inv_map_of_ringHom F g hg hσ j
    have h₂ := LargeCharacteristic.CharZero.MonicSystem.inv_map_of_ringHom (F.map (LargeCharacteristic.extendVar σ k).toRingHom) g hg hσ' j
    have h₃ := LargeCharacteristic.CharZero.MonicSystem.scaling_inv_le_inv_extendVar (F.map (MvPowerSeries.map (σ := σ) j)) hΩ g hg hσ₁
    rw [LargeCharacteristic.MonicSystem.map_map, ← LargeCharacteristic.MonicSystem.transport_extendVar_map_comm,
      ← LargeCharacteristic.MonicSystem.map_map, h₁, h₂] at h₃
    exact h₃

end ExtendVar

end LargeCharacteristic.CharZero

end
