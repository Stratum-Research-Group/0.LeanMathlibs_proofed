import Mathlib

namespace LargeCharacteristic

theorem localNakayama_span_eq_maximalIdeal {A : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (s : Set A) (hs : s ⊆ IsLocalRing.maximalIdeal A)
    (h : IsLocalRing.maximalIdeal A ≤ Ideal.span s ⊔ IsLocalRing.maximalIdeal A ^ 2) :
    Ideal.span s = IsLocalRing.maximalIdeal A := by
  refine le_antisymm (Ideal.span_le.2 hs) ?_
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
    (IsLocalRing.maximalIdeal_le_jacobson ⊥) ?_
  rwa [Ideal.smul_eq_mul, ← pow_two]

end LargeCharacteristic
