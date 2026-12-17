import LargeCharacteristic.Invariant.AnyField
import LargeCharacteristic.Invariant.TayInvariance

noncomputable section

namespace LargeCharacteristic

namespace MonicSystem

open scoped ENNReal

universe u

variable {p N : ℕ} [Fact p.Prime] {σ ι : Type*} {k : Type u} [Fintype σ] [Field k] [CharP k p]
  (F : MonicSystem (MvPowerSeries σ k) ι)

variable [Finite ι] [NeZero N] (g : Gauge N) (hg : g.Good p) (hσ : Fintype.card σ ≤ N)
include hg hσ

theorem inv_map_of_isTayMap {β σ' : Type*} {k' : Type u} [Field k'] [CharP k' p] {j : k →+* k'}
    {b : β → k} {s : Set β} [Fintype s] [Fintype σ']
    {θ : MvPowerSeries σ k →+* MvPowerSeries (σ ⊕ (s ⊕ σ')) k'} (hθ : IsTayMap p j b s θ)
    (hcard : Fintype.card (σ ⊕ (s ⊕ σ')) + 1 ≤ N) : (F.map θ).inv g = F.inv g := by
  refine le_antisymm (le_iInf₂ fun c v => le_iInf fun had => ?_) (F.riTay_inv_le hθ g hg hcard)
  obtain ⟨v', -, hw, -, h'⟩ := F.riTay_admissible_map hθ had
  refine ((F.map θ).inv_le g h').trans ?_
  rw [hw, g.psi_sum_elim_zero v.nonneg (by rw [Fintype.card_sum] at hcard; omega)]

theorem IsOptimal.map_of_isTayMap {β σ' : Type*} {k' : Type u} [Field k'] [CharP k' p] {j : k →+* k'}
    {b : β → k} {s : Set β} [Fintype s] [Fintype σ']
    {θ : MvPowerSeries σ k →+* MvPowerSeries (σ ⊕ (s ⊕ σ')) k'} (hθ : IsTayMap p j b s θ)
    (hcard : Fintype.card (σ ⊕ (s ⊕ σ')) + 1 ≤ N) {c : ι → MvPowerSeries σ k} {v : Centre σ k}
    (h : F.IsOptimal g c v) :
    ∃ v' : Centre (σ ⊕ (s ⊕ σ')) k',
      v'.Y = Sum.elim (fun z => θ (v.Y z)) (fun u => MvPowerSeries.X (Sum.inr u)) ∧
      v'.w = Sum.elim v.w 0 ∧ (∀ a, v'.ideal a = (v.ideal a).map θ) ∧
      (F.map θ).IsOptimal g (fun i => θ (c i)) v' := by
  obtain ⟨v', hY, hw, hI, h'⟩ := F.riTay_admissible_map hθ h.1
  exact ⟨v', hY, hw, hI, h', by
    rw [hw, g.psi_sum_elim_zero v.nonneg (by rw [Fintype.card_sum] at hcard; omega), h.2, F.inv_map_of_isTayMap g hg hσ hθ hcard]⟩

end MonicSystem

end LargeCharacteristic

end
