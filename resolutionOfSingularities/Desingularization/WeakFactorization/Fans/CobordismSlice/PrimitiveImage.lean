import Desingularization.WeakFactorization.Fans.CobordismSlice.Projection
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.CobordismSlice
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

theorem gcd_nonneg {d : ℕ} (w : Fin d → ℤ) : 0 ≤ Finset.univ.gcd w := by
  exact Int.nonneg_of_normalize_eq_self Finset.normalize_gcd

theorem gcd_pos {d : ℕ} {w : Fin d → ℤ} (hw : w ≠ 0) : 0 < Finset.univ.gcd w := by
  refine lt_of_le_of_ne (gcd_nonneg w) (fun h0 => hw ?_)
  funext i
  exact Finset.gcd_eq_zero_iff.1 h0.symm i (Finset.mem_univ i)

theorem cast_primitive {d : ℕ} {w : Fin d → ℤ} (hw : w ≠ 0) :
    toRatVec (primitivePart w) = ((Finset.univ.gcd w : ℤ) : ℚ)⁻¹ • toRatVec w := by
  have hg : ((Finset.univ.gcd w : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (gcd_pos hw).ne'
  funext i
  have hdvd : Finset.univ.gcd w ∣ w i := Finset.gcd_dvd (Finset.mem_univ i)
  simp only [toRatVec, primitivePart, Pi.smul_apply, smul_eq_mul]
  rw [Int.cast_div hdvd hg, div_eq_inv_mul]

variable {m : ℕ}

noncomputable def projectionContent (v : Fin (m + 1) → ℤ) : ℚ := ((Finset.univ.gcd (projInt v) : ℤ) : ℚ)

def primitiveProjection (v : Fin (m + 1) → ℤ) : Fin m → ℤ := primitivePart (projInt v)

theorem primitiveImage_eq_image (σ : Finset (Fin (m + 1) → ℤ)) : projImage σ = σ.image primitiveProjection := rfl

theorem projectionContent_nonneg (v : Fin (m + 1) → ℤ) : 0 ≤ projectionContent v := by
  unfold projectionContent
  exact_mod_cast gcd_nonneg _

theorem ProjectionIndependent.mono {σ τ : Finset (Fin (m + 1) → ℤ)} (h : ProjectionIndependent σ) (hτ : τ ⊆ σ) : ProjectionIndependent τ := by
  exact h.comp (Set.inclusion (Finset.coe_subset.2 hτ)) (Set.inclusion_injective _)

theorem projection_ne_zero {σ : Finset (Fin (m + 1) → ℤ)} (h : ProjectionIndependent σ) {v : Fin (m + 1) → ℤ} (hv : v ∈ σ) :
    projInt v ≠ 0 := by
  intro h0
  apply h.ne_zero ⟨v, hv⟩
  funext i
  have hi := congrFun h0 i
  simp only [projInt, Pi.zero_apply] at hi
  simp [projRat, toRatVec, hi]

theorem projectionContent_pos {σ : Finset (Fin (m + 1) → ℤ)} (h : ProjectionIndependent σ) {v : Fin (m + 1) → ℤ} (hv : v ∈ σ) : 0 < projectionContent v := by
  unfold projectionContent
  exact_mod_cast gcd_pos (projection_ne_zero h hv)

theorem projection_cast_eq_smul {σ : Finset (Fin (m + 1) → ℤ)} (h : ProjectionIndependent σ) {v : Fin (m + 1) → ℤ} (hv : v ∈ σ) :
    projRat (toRatVec v) = projectionContent v • toRatVec (primitiveProjection v) := by
  have hc : projectionContent v ≠ 0 := (projectionContent_pos h hv).ne'
  unfold primitiveProjection
  rw [cast_primitive (projection_ne_zero h hv), smul_smul]
  unfold projectionContent at hc ⊢
  rw [mul_inv_cancel₀ hc, one_smul]
  rfl

theorem primitiveProjection_injOn {σ : Finset (Fin (m + 1) → ℤ)} (h : ProjectionIndependent σ) : Set.InjOn primitiveProjection (σ : Set (Fin (m + 1) → ℤ)) := by
  intro v hv w hw hvw
  have ev := projection_cast_eq_smul h hv
  have ew := projection_cast_eq_smul h hw
  have hcv := (projectionContent_pos h hv).ne'
  have hcw := (projectionContent_pos h hw).ne'
  have key : projectionContent w • (fun x : ((σ : Set (Fin (m + 1) → ℤ))) => projRat (toRatVec (x : Fin (m + 1) → ℤ))) ⟨v, hv⟩ =
      projectionContent v • (fun x : ((σ : Set (Fin (m + 1) → ℤ))) => projRat (toRatVec (x : Fin (m + 1) → ℤ))) ⟨w, hw⟩ := by
    simp only
    rw [ev, ew, hvw, smul_smul, smul_smul, mul_comm]
  have := h.eq_of_smul_apply_eq_smul_apply _ _ _ _ hcw key
  exact congrArg Subtype.val this

theorem card_primitiveImage {σ : Finset (Fin (m + 1) → ℤ)} (h : ProjectionIndependent σ) : (projImage σ).card = σ.card := by
  rw [primitiveImage_eq_image]
  exact Finset.card_image_of_injOn (primitiveProjection_injOn h)

private theorem mem_rationalCone_toRatVec {k : ℕ} (s : Finset (Fin k → ℤ)) (x : Fin k → ℚ) :
    x ∈ rationalCone s ↔ ∃ c : (Fin k → ℤ) → ℚ, (∀ v, 0 ≤ c v) ∧ x = ∑ v ∈ s, c v • toRatVec v :=
  Iff.rfl

private theorem projRat_sum_smul (s : Finset (Fin (m + 1) → ℤ)) (c : (Fin (m + 1) → ℤ) → ℚ)
    (f : (Fin (m + 1) → ℤ) → Fin (m + 1) → ℚ) :
    projRat (∑ v ∈ s, c v • f v) = ∑ v ∈ s, c v • projRat (f v) := by
  funext i
  simp [projRat, Finset.sum_apply]

theorem cone_primitiveImage {σ : Finset (Fin (m + 1) → ℤ)} (h : ProjectionIndependent σ) : rationalCone (projImage σ) = projRat '' rationalCone σ := by
  have hinj := primitiveProjection_injOn h
  ext x
  rw [mem_rationalCone_toRatVec, Set.mem_image]
  simp only [mem_rationalCone_toRatVec]
  rw [primitiveImage_eq_image]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨∑ v ∈ σ, (c (primitiveProjection v) / projectionContent v) • toRatVec v,
      ⟨fun v => c (primitiveProjection v) / projectionContent v,
        fun v => div_nonneg (hc _) (projectionContent_nonneg v), rfl⟩, ?_⟩
    rw [projRat_sum_smul, Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    rw [projection_cast_eq_smul h hv, smul_smul, div_mul_cancel₀ _ (projectionContent_pos h hv).ne']
  · rintro ⟨y, ⟨c, hc, rfl⟩, rfl⟩
    refine ⟨fun u => ∑ v ∈ σ.filter (fun v => primitiveProjection v = u), c v * projectionContent v,
      fun u => Finset.sum_nonneg (fun v _ => mul_nonneg (hc v) (projectionContent_nonneg v)), ?_⟩
    rw [projRat_sum_smul]
    have hmaps : ∀ v ∈ σ, primitiveProjection v ∈ σ.image primitiveProjection :=
      fun v hv => Finset.mem_image_of_mem _ hv
    calc ∑ v ∈ σ, c v • projRat (toRatVec v)
        = ∑ v ∈ σ, (c v * projectionContent v) • toRatVec (primitiveProjection v) := by
          refine Finset.sum_congr rfl (fun v hv => ?_)
          rw [projection_cast_eq_smul h hv, smul_smul]
      _ = ∑ u ∈ σ.image primitiveProjection, ∑ v ∈ σ.filter (fun v => primitiveProjection v = u),
            (c v * projectionContent v) • toRatVec (primitiveProjection v) :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ = _ := by
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl (fun v hv => ?_)
          rw [(Finset.mem_filter.1 hv).2]

theorem primitiveImage_filter {σ : Finset (Fin (m + 1) → ℤ)} {τ : Finset (Fin m → ℤ)} (hτ : τ ⊆ projImage σ) :
    projImage (σ.filter (fun v => primitiveProjection v ∈ τ)) = τ := by
  rw [primitiveImage_eq_image] at hτ ⊢
  ext u
  constructor
  · intro hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
    exact (Finset.mem_filter.1 hv).2
  · intro hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (hτ hu)
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hv, hu⟩)

end Desingularization.WeakFactorization.Fans.CobordismSlice
