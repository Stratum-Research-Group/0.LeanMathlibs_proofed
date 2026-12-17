import LargeCharacteristic.Invariant.AnyField
import LargeCharacteristic.CharZero.Defs
import LargeCharacteristic.CharZero.MonicSystemScaling
import LargeCharacteristic.CharZero.MonicSystemDescent

noncomputable section

universe u

open scoped ENNReal

namespace LargeCharacteristic.CharZero

section AnyField

variable {N : ℕ} {σ ι : Type*} {k : Type u} [Fintype σ] [Field k] [CharZero k]
  (F : MonicSystem (MvPowerSeries σ k) ι)
variable [Finite ι] [NeZero N] (g : Gauge N) (hg : GoodLarge g) (hσ : Fintype.card σ ≤ N)
include hg hσ

private theorem anyField_inv_map_of_isSaturatedField {Ω : Type u} [Field Ω] [CharZero Ω] (j : k →+* Ω)
    (hΩ : IsSaturatedField Ω) : (F.map (MvPowerSeries.map (σ := σ) j)).inv g = F.inv g := by
  refine le_antisymm (F.inv_map_le j g) ?_
  by_cases htop : (F.map (MvPowerSeries.map (σ := σ) j)).inv g = ⊤
  · rw [htop]
    exact le_top
  obtain ⟨c, v, hopt⟩ := (F.map (MvPowerSeries.map (σ := σ) j)).attain_exists_isOptimal hΩ g hσ htop
  obtain ⟨c', v', hadm, hw, -, -⟩ := MonicSystem.descentZero_exists_admissible F j hΩ g hg hσ hopt
  calc F.inv g ≤ ENNReal.ofReal (g.psi v'.w) := F.inv_le g hadm
    _ = (F.map (MvPowerSeries.map (σ := σ) j)).inv g := by rw [hw, hopt.2]

theorem MonicSystem.exists_isOptimal (hinv : F.inv g ≠ ⊤) :
    ∃ (c : ι → MvPowerSeries σ k) (v : Centre σ k), F.IsOptimal g c v := by
  obtain ⟨Ω, _, hΩ0, ⟨j⟩, hΩ⟩ := exists_isSaturatedField k
  have heq := anyField_inv_map_of_isSaturatedField F g hg hσ j hΩ
  have htop : (F.map (MvPowerSeries.map (σ := σ) j)).inv g ≠ ⊤ := heq ▸ hinv
  obtain ⟨c, v, hopt⟩ := (F.map (MvPowerSeries.map (σ := σ) j)).attain_exists_isOptimal hΩ g hσ htop
  obtain ⟨c', v', hadm, hw, -, -⟩ := MonicSystem.descentZero_exists_admissible F j hΩ g hg hσ hopt
  exact ⟨c', v', hadm, by rw [hw, hopt.2, heq]⟩

theorem MonicSystem.IsOptimal.weights_rational {c : ι → MvPowerSeries σ k} {v : Centre σ k}
    (h : F.IsOptimal g c v) (s : σ) : ∃ q : ℚ, v.w s = q := by
  exact F.attain_weights_rational g hσ h s

theorem MonicSystem.inv_map_of_ringHom {k' : Type u} [Field k'] [CharZero k'] (j : k →+* k') :
    (F.map (MvPowerSeries.map (σ := σ) j)).inv g = F.inv g := by
  obtain ⟨Ω, _, hΩ0, ⟨j'⟩, hΩ⟩ := exists_isSaturatedField k'
  have h₁ := anyField_inv_map_of_isSaturatedField (F.map (MvPowerSeries.map (σ := σ) j)) g hg hσ j' hΩ
  have h₂ := anyField_inv_map_of_isSaturatedField F g hg hσ (j'.comp j) hΩ
  rw [MonicSystem.map_map, ← MvPowerSeries.map_comp] at h₁
  rw [← h₁, h₂]

theorem MonicSystem.IsOptimal.map_of_ringHom {k' : Type u} [Field k'] [CharZero k'] (j : k →+* k')
    {c : ι → MvPowerSeries σ k} {v : Centre σ k} (h : F.IsOptimal g c v) :
    ∃ v' : Centre σ k', v'.Y = (fun s => MvPowerSeries.map j (v.Y s)) ∧ v'.w = v.w ∧
      (∀ a, v'.ideal a = (v.ideal a).map (MvPowerSeries.map (σ := σ) j)) ∧
      (F.map (MvPowerSeries.map (σ := σ) j)).IsOptimal g (fun i => MvPowerSeries.map j (c i)) v' := by
  obtain ⟨v', hY, hw, hI, h'⟩ := F.transport_admissible_map j h.1
  exact ⟨v', hY, hw, hI, h', by rw [hw, h.2, MonicSystem.inv_map_of_ringHom F g hg hσ j]⟩

end AnyField

end LargeCharacteristic.CharZero

end
