import Mathlib
import Foliation.AllRanks.Global.Stages.ValuationExtensionStatement

noncomputable section

namespace Foliation.AllRanks.Global.Stages

universe u

theorem exists_valuationSubring_comap_eq {K E : Type u} [Field K] [Field E] [Algebra K E] (V : ValuationSubring K) :
    ∃ W : ValuationSubring E, W.comap (algebraMap K E) = V := by
  classical
  let A : Subring E := V.toSubring.map (algebraMap K E)
  let f : V →+* A := ((algebraMap K E).comp V.toSubring.subtype).codRestrict A fun x => ⟨x, x.2, rfl⟩
  have hf : Function.Bijective f := ⟨fun x y h => Subtype.ext ((algebraMap K E).injective (congrArg Subtype.val h)),
    fun ⟨_, ⟨x, hx, rfl⟩⟩ => ⟨⟨x, hx⟩, rfl⟩⟩
  let e : V ≃+* A := RingEquiv.ofBijective f hf
  let I : Ideal A := (IsLocalRing.maximalIdeal V).map e
  have hI : I ≠ ⊤ := (Ideal.map_isMaximal_of_equiv e (p := IsLocalRing.maximalIdeal V)).ne_top
  obtain ⟨W, hAW, hIW⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  refine ⟨W, le_antisymm ?_ ?_⟩
  · intro x hx
    by_contra hxV
    have hx0 : x ≠ 0 := fun h => hxV (h ▸ V.zero_mem)
    have hi : x⁻¹ ∈ V := (V.mem_or_inv_mem x).resolve_left hxV
    have hvx : 1 < V.valuation x := by
      by_contra h; push Not at h; exact hxV ((V.valuation_le_one_iff x).1 h)
    have hnu : (⟨x⁻¹, hi⟩ : V) ∈ IsLocalRing.maximalIdeal V := by
      rw [V.valuation_lt_one_iff]
      show V.valuation x⁻¹ < 1
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hvx
    have h1 : algebraMap K E x⁻¹ ∈ W.nonunits := hIW ⟨e ⟨x⁻¹, hi⟩, Ideal.mem_map_of_mem _ hnu, rfl⟩
    have h2 : algebraMap K E x ∈ W := hx
    rw [ValuationSubring.mem_nonunits_iff] at h1
    have h3 := (W.valuation_le_one_iff _).2 h2
    rw [map_inv₀, map_inv₀] at h1
    have h4 : 1 < W.valuation (algebraMap K E x) := by
      by_contra h; push Not at h
      have hne : W.valuation (algebraMap K E x) ≠ 0 := by
        rw [Valuation.ne_zero_iff, map_ne_zero_iff _ (algebraMap K E).injective]; exact hx0
      exact absurd h1 (not_lt.2 (one_le_inv₀ (pos_iff_ne_zero.2 hne) |>.2 h))
    exact absurd h3 (not_le.2 h4)
  · intro x hx
    exact hAW ⟨x, hx, rfl⟩

end Foliation.AllRanks.Global.Stages
