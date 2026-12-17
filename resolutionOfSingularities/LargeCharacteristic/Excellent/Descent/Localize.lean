import LargeCharacteristic.Descent.Localize
import LargeCharacteristic.Excellent.Defs
import LargeCharacteristic.Excellent.FiniteTypeStable

noncomputable section

namespace LargeCharacteristic.Excellent

namespace Descent

open IsLocalRing LargeCharacteristic.Descent

universe u

variable {k : Type u} [Field k] {d : ℕ} {O : Type u} [CommRing O] [Algebra k O]

theorem eftLocal_localization (hO : ExcLocal k d O) (y : Ideal O) [y.IsPrime] :
    ExcLocal k d (Localization.AtPrime y) := by
  have := hO.isLocalRing
  have := hO.isDomain
  refine ⟨inferInstance, inferInstance,
    isExcellentRing_localization y.primeCompl _ hO.excellent, ?_, ?_⟩
  · rw [IsLocalization.AtPrime.ringKrullDim_eq_height y (Localization.AtPrime y)]
    exact y.height_le_ringKrullDim_of_isPrime.trans hO.dim_le
  · obtain ⟨s, hs⟩ := hO.infinite_field
    refine ⟨algebraMap O _ s, fun g hg => ?_⟩
    rw [Polynomial.aeval_algebraMap_apply]
    exact (hs g hg).map _

end Descent

end LargeCharacteristic.Excellent

end
