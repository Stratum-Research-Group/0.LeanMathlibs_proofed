import Foliation.Curves.Local.Derivations.HenselLiftUniversalProperty

open Polynomial IsLocalRing

universe u

namespace Foliation.Curves.Local.Derivations

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

theorem henselizationInIsHenselizationOfNormal (K : IntermediateField k Ω) : HenselizationInIsHenselizationOfNormal K := by
  intro h S hS hSn
  have := h.2.1
  have := h.1
  have hac := h.2.2.isAlgClosed
  have htriv1 : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1 := h.2.2.norm_algebraMap_eq_one
  refine ⟨fun s hs => subset_henselizationIn' _ hs, isDominatedHenselianSubring_henselizationIn_of_norm_le_one hac (norm_algebraMap_le_one_of_isStandardSetup h) _ hS, ?_⟩
  intro B _ _ _ _ φ hφ0
  have hφ : MapIsLocal φ := hφ0
  refine ⟨henselLiftAlgHom hac htriv1 hS hSn hφ, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨η, hη, hxη⟩ := (mem_henselizationIn_iff_exists_henselRootMinpoly hac htriv1 hS hSn).1 x.2
    rw [henselLiftAlgHom_apply, henselLift_eq_localizationLift hac htriv1 hS hSn hφ hη hxη]
    exact localizationLift_mem_maximalIdeal hφ hS hSn hη hxη hx
  · intro s x hsx
    rw [henselLiftAlgHom_apply, ← hsx, henselLift_coe hac htriv1 hS hSn hφ s]
  · rintro ψ' ⟨hloc, hext⟩
    ext x
    obtain ⟨η, hη, hxη⟩ := (mem_henselizationIn_iff_exists_henselRootMinpoly hac htriv1 hS hSn).1 x.2
    have hle : adjoinLocalization S η ≤ henselizationIn k (S : Set Ω) := adjoinLocalization_le_henselizationIn hac (norm_algebraMap_le_one_of_isStandardSetup h) hS hη.isHenselRoot
    classical
    let χ : Ω → B := fun z => if hz : z ∈ henselizationIn k (S : Set Ω) then ψ' ⟨z, hz⟩ else 0
    have hχ : ∀ z (hz : z ∈ henselizationIn k (S : Set Ω)), χ z = ψ' ⟨z, hz⟩ := fun z hz => dif_pos hz
    have hR : IsRingLikeExtension φ χ (adjoinLocalization S η) := by
      refine ⟨fun a ha b hb => ?_, fun a ha b hb => ?_, fun s => ?_⟩
      · rw [hχ _ (hle (add_mem ha hb)), hχ _ (hle ha), hχ _ (hle hb), ← _root_.map_add]; rfl
      · rw [hχ _ (hle (mul_mem ha hb)), hχ _ (hle ha), hχ _ (hle hb), ← _root_.map_mul]; rfl
      · rw [hχ _ (subset_henselizationIn' _ s.2)]; exact hext s _ rfl
    have hηm : χ η ∈ maximalIdeal B := by
      rw [hχ _ (hle (self_mem_adjoinLocalization S η))]; exact hloc _ hη.2.1
    have hu := localizationLift_unique hφ hS hSn hη hR hηm x hxη
    rw [hχ _ x.2] at hu
    rw [hu, henselLiftAlgHom_apply, henselLift_eq_localizationLift hac htriv1 hS hSn hφ hη hxη]

end Foliation.Curves.Local.Derivations
