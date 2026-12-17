import LargeCharacteristic.GaugeFacts

noncomputable section

namespace LargeCharacteristic.CharZero

def GoodLarge {N : ℕ} [NeZero N] (g : Gauge N) : Prop :=
  ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → g.Good p

theorem exists_goodLarge (N : ℕ) [NeZero N] : ∃ g : Gauge N, GoodLarge g := by
  obtain ⟨g, p₀, h⟩ := Gauge.exists_good N
  exact ⟨g, p₀, h⟩

end LargeCharacteristic.CharZero

end
