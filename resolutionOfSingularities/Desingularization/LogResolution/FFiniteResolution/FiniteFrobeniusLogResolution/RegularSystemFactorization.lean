import Mathlib
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.RegularLocalRingQuotient

namespace Desingularization.LogResolution.FFiniteRings.PDegree.EmbeddedResolution
universe u

open IsLocalRing in
theorem linearIndependent_toCotangent_of_span_eq_maximalIdeal {R : Type u} [CommRing R] [IsRegularLocalRing R] {m : ℕ} (z : Fin m → R)
    (hz : Ideal.span (Set.range z) = IsLocalRing.maximalIdeal R) (hdim : ringKrullDim R = m)
    (hzm : ∀ i, z i ∈ maximalIdeal R) :
    LinearIndependent (ResidueField R)
      (fun j => (maximalIdeal R).toCotangent ⟨z j, hzm j⟩ : Fin m → CotangentSpace R) := by
  have hfr : Module.finrank (ResidueField R) (CotangentSpace R) = m := by
    have h := (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance
    rw [hdim] at h
    exact_mod_cast h
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · rw [top_le_iff]
    have hr : Set.range (fun j => (maximalIdeal R).toCotangent ⟨z j, hzm j⟩) =
        (maximalIdeal R).toCotangent '' Set.range (fun j => (⟨z j, hzm j⟩ : maximalIdeal R)) := by
      rw [← Set.range_comp]; rfl
    rw [hr, IsLocalRing.CotangentSpace.span_image_eq_top_iff]
    apply Submodule.map_injective_of_injective (maximalIdeal R).injective_subtype
    rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp]
    exact hz
  · rw [Fintype.card_fin, hfr]

end Desingularization.LogResolution.FFiniteRings.PDegree.EmbeddedResolution
