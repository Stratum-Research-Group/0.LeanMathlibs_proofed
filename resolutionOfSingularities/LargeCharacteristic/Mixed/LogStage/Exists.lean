import LargeCharacteristic.Mixed.LogStage.ExistsProof

noncomputable section

universe u

namespace LargeCharacteristic.Mixed

theorem exists_logStageInvariant (d : ℕ) : ∃ p₀ : ℕ, Nonempty (LogStageInvariant.{u} p₀ d) :=
  exists_logStageInvariant' d

end LargeCharacteristic.Mixed

end
