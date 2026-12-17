import Mathlib
import Desingularization.SemistableReduction.StrictSemistability.KnudsenMumfordWaterman
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.RationalExtension

namespace Desingularization.SemistableReduction.RationalConeComplexes

open Desingularization.SemistableReduction.KnudsenMumfordWaterman

theorem sum_image_toRatVec {r : ℕ} {M : Type*} [AddCommMonoid M] (S : Finset (Fin r → ℤ)) (h : RatVec r → M) :
    ∑ w ∈ S.image toRatVec, h w = ∑ v ∈ S, h (toRatVec v) :=
  Finset.sum_image fun _ _ _ _ e => injective_toRatVec e

theorem ratExtendForm_sum_smul_toRatVec {r : ℕ} (u : (Fin r → ℤ) →+ ℤ) (S : Finset (Fin r → ℤ)) (c : (Fin r → ℤ) → ℚ) :
    ratExtendForm u (∑ v ∈ S, c v • toRatVec v) = ∑ v ∈ S, c v * (u v : ℚ) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_smul, ratExtendForm_toRatVec, smul_eq_mul]

theorem mem_finiteCone_of_mem {r : ℕ} {S : Finset (RatVec r)} {v : RatVec r} (hv : v ∈ S) : v ∈ finiteCone S := by
  classical
  refine ⟨fun w => if w = v then 1 else 0, fun w => by dsimp only; split_ifs <;> norm_num, ?_⟩
  rw [Finset.sum_eq_single v]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd hv h

theorem finiteCone_mono {r : ℕ} {S T : Finset (RatVec r)} (h : S ⊆ T) : finiteCone S ⊆ finiteCone T := by
  classical
  rintro x ⟨a, ha, rfl⟩
  refine ⟨fun v => if v ∈ S then a v else 0, fun v => by dsimp only; split_ifs <;> simp [ha], ?_⟩
  rw [← Finset.sum_subset h]
  · exact Finset.sum_congr rfl fun v hv => by simp [hv]
  · intro v _ hv; simp [hv]

theorem finiteCone_subset_ratSpan {r : ℕ} (S : Finset (RatVec r)) : finiteCone S ⊆ ratSpan S := by
  rintro x ⟨a, _, rfl⟩
  exact Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _ (Submodule.subset_span hv)

theorem eq_zero_of_mem_finiteCone_empty {r : ℕ} {x : RatVec r} (hx : x ∈ finiteCone (∅ : Finset (RatVec r))) : x = 0 := by
  obtain ⟨a, _, rfl⟩ := hx
  simp

theorem finiteCone_image_of_injective {r r' : ℕ} (f : RatVec r →ₗ[ℚ] RatVec r') (hf : Function.Injective f)
    (S : Finset (RatVec r)) : finiteCone (S.image f) = f '' finiteCone S := by
  classical
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨∑ v ∈ S, a (f v) • v, ⟨fun v => a (f v), fun v => ha _, rfl⟩, ?_⟩
    rw [Finset.sum_image fun _ _ _ _ e => hf e, map_sum]
    simp [map_smul]
  · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩
    refine ⟨fun w => a (Function.invFun f w), fun w => ha _, ?_⟩
    rw [Finset.sum_image fun _ _ _ _ e => hf e, map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_smul]; dsimp only; rw [Function.leftInverse_invFun hf v]

theorem image_toRatVec_image_ratExtendMap {r r' : ℕ} (f : (Fin r → ℤ) →+ (Fin r' → ℤ)) (S : Finset (Fin r → ℤ)) :
    (S.image toRatVec).image (ratExtendMap f) = (S.image f).image toRatVec := by
  classical
  rw [Finset.image_image, Finset.image_image]
  congr 1
  funext v
  exact ratExtendMap_toRatVec f v

theorem image_ratExtendMap_finiteCone {r r' : ℕ} (f : (Fin r → ℤ) →+ (Fin r' → ℤ)) (hf : Function.Injective f)
    (S : Finset (Fin r → ℤ)) : ratExtendMap f '' finiteCone (S.image toRatVec) = finiteCone ((S.image f).image toRatVec) := by
  rw [← image_toRatVec_image_ratExtendMap, finiteCone_image_of_injective _ (ratExtendMap_injective f hf)]

theorem ratExtendForm_nonneg_and_eq_zero_iff {r : ℕ} (V : Finset (Fin r → ℤ)) (u : (Fin r → ℤ) →+ ℤ) (hu : ∀ v ∈ V, 0 ≤ u v)
    {x : RatVec r} (hx : x ∈ finiteCone (V.image toRatVec)) :
    0 ≤ ratExtendForm u x ∧ (ratExtendForm u x = 0 ↔ x ∈ finiteCone ((V.filter fun v => u v = 0).image toRatVec)) := by
  classical
  obtain ⟨a, ha, rfl⟩ := hx
  rw [sum_image_toRatVec, ratExtendForm_sum_smul_toRatVec]
  have hnn : ∀ v ∈ V, 0 ≤ a (toRatVec v) * (u v : ℚ) := fun v hv =>
    mul_nonneg (ha _) (by exact_mod_cast hu v hv)
  refine ⟨Finset.sum_nonneg hnn, fun h => ?_, fun h => ?_⟩
  · rw [Finset.sum_eq_zero_iff_of_nonneg hnn] at h
    refine ⟨a, ha, ?_⟩
    rw [sum_image_toRatVec, Finset.sum_filter_of_ne]
    intro v hv hne
    have h0 := h v hv
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact absurd (by rw [h1, zero_smul]) hne
    · exact_mod_cast h1
  · obtain ⟨b, _, hb⟩ := h
    rw [sum_image_toRatVec] at hb
    rw [← ratExtendForm_sum_smul_toRatVec, hb, ratExtendForm_sum_smul_toRatVec]
    refine Finset.sum_eq_zero fun v hv => ?_
    rw [(Finset.mem_filter.1 hv).2]; simp

end Desingularization.SemistableReduction.RationalConeComplexes
