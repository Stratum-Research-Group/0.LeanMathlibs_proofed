import LargeCharacteristic.Excellent.Defs
import LargeCharacteristic.Excellent.Descent.StageInvariant

noncomputable section

universe u

namespace LargeCharacteristic

namespace Excellent

theorem exists_excStageInvariant (d : ℕ) :
    ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ ≤ p →
      ∀ (k : Type u) [Field k] [CharP k p], Nonempty (ExcStageInvariant k d) :=
  Descent.exists_stageInvariant.{u} d

end Excellent

end LargeCharacteristic

end
