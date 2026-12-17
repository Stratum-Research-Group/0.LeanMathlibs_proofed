import Mathlib

universe u v

open IsLocalRing

namespace LargeCharacteristic.BlowUp

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
  [IsNoetherianRing A] [IsNoetherianRing B] [Algebra A B] [Module.Flat A B]
  [IsLocalHom (algebraMap A B)]

theorem ringKrullDim_eq_of_flat_map_maximalIdeal
    (hm : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B) :
    ringKrullDim B = ringKrullDim A := by
  have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal A) (maximalIdeal B)
  rw [hm, Ideal.map_quotient_self] at h
  have h0 : (⊥ : Ideal (B ⧸ maximalIdeal B)).height = 0 := by
    rw [Ideal.height_eq_zero_iff, IsDomain.minimalPrimes_eq_singleton_bot]
    rfl
  rw [h0, add_zero] at h
  rw [← maximalIdeal_height_eq_ringKrullDim, ← maximalIdeal_height_eq_ringKrullDim, h]

private theorem span_set_eq_maximalIdeal_of_flat_map_maximalIdeal
    (hm : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B) (s : Set A)
    (hz : Ideal.span (algebraMap A B '' s) = maximalIdeal B) :
    Ideal.span s = maximalIdeal A := by
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  rw [← Ideal.map_span] at hz
  have h1 := Ideal.comap_map_eq_self_of_faithfullyFlat (B := B) (Ideal.span s)
  have h2 := Ideal.comap_map_eq_self_of_faithfullyFlat (B := B) (maximalIdeal A)
  rw [hz] at h1
  rw [← h1, ← h2, hm]

private theorem span_eq_top_iff_span_val_eq_maximalIdeal (t : Set (maximalIdeal B)) :
    Submodule.span B t = ⊤ ↔ Ideal.span (Subtype.val '' t) = maximalIdeal B := by
  rw [← (Submodule.map_injective_of_injective (Submodule.injective_subtype _)).eq_iff,
    Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
  rfl

private theorem spanFinrank_le_of_flat_map_maximalIdeal
    (hm : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B) :
    (maximalIdeal A).spanFinrank ≤ (maximalIdeal B).spanFinrank := by
  have hmem : ∀ a : maximalIdeal A, algebraMap A B a ∈ maximalIdeal B := fun a =>
    hm ▸ Ideal.mem_map_of_mem _ a.2
  let w : maximalIdeal A → maximalIdeal B := fun a => ⟨algebraMap A B a, hmem a⟩
  let v : maximalIdeal A → CotangentSpace B := fun a => (maximalIdeal B).toCotangent (w a)
  have hv : Submodule.span (ResidueField B) (Set.range v) = ⊤ := by
    have : Set.range v = (maximalIdeal B).toCotangent '' Set.range w := by
      rw [← Set.range_comp]; rfl
    rw [this, CotangentSpace.span_image_eq_top_iff, span_eq_top_iff_span_val_eq_maximalIdeal,
      ← Set.range_comp]
    have hr : Set.range (Subtype.val ∘ w) = algebraMap A B '' (maximalIdeal A : Set A) := by
      ext x; simp [w]
    rw [hr, ← hm]
    rfl
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' (ResidueField B) v
  let bas : Module.Basis κ (ResidueField B) (CotangentSpace B) :=
    Module.Basis.mk hli (by rw [hsp, hv])
  have : Finite κ := Module.Finite.finite_basis bas
  let z : κ → A := fun i => (a i : A)
  have hzinj : Function.Injective z := fun i j h => ha (Subtype.ext h)
  have hz : Ideal.span (Set.range z) = maximalIdeal A := by
    apply span_set_eq_maximalIdeal_of_flat_map_maximalIdeal (B := B) hm
    have h3 : Submodule.span (ResidueField B)
        ((maximalIdeal B).toCotangent '' Set.range (w ∘ a)) = ⊤ := by
      rw [← Set.range_comp, ← hv, ← hsp]; rfl
    rw [CotangentSpace.span_image_eq_top_iff, span_eq_top_iff_span_val_eq_maximalIdeal,
      ← Set.range_comp] at h3
    have hr : algebraMap A B '' Set.range z = Set.range (Subtype.val ∘ w ∘ a) := by
      rw [← Set.range_comp]; rfl
    rw [hr, h3]
  rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace B, Module.finrank_eq_nat_card_basis bas,
    ← hz, ← Set.ncard_range_of_injective hzinj]
  exact Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range z)

private theorem spanFinrank_eq_of_flat_map_maximalIdeal
    (hm : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B) :
    (maximalIdeal B).spanFinrank = (maximalIdeal A).spanFinrank := by
  refine le_antisymm ?_ (spanFinrank_le_of_flat_map_maximalIdeal hm)
  rw [← hm]
  exact Ideal.spanFinrank_map_le_of_fg _ (maximalIdeal A).fg_of_isNoetherianRing

theorem isRegularLocalRing_iff_of_flat_map_maximalIdeal
    (hm : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B) :
    IsRegularLocalRing A ↔ IsRegularLocalRing B := by
  rw [isRegularLocalRing_iff, isRegularLocalRing_iff, ringKrullDim_eq_of_flat_map_maximalIdeal hm,
    spanFinrank_eq_of_flat_map_maximalIdeal hm]

theorem span_eq_maximalIdeal_of_flat_map_maximalIdeal
    (hm : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B) {m : ℕ} (z : Fin m → A)
    (hz : Ideal.span (Set.range (algebraMap A B ∘ z)) = maximalIdeal B) :
    Ideal.span (Set.range z) = maximalIdeal A := by
  apply span_set_eq_maximalIdeal_of_flat_map_maximalIdeal (B := B) hm
  rwa [← Set.range_comp]

end LargeCharacteristic.BlowUp
