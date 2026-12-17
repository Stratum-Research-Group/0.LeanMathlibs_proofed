import Desingularization.WeakFactorization.Fans.CobordismSlice.SliceFunctionBound
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.CobordismSlice
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

theorem projection_add_smul_vertical {m : ℕ} (u : Fin (m + 1) → ℚ) (s : ℚ) : projRat (u + s • vertical) = projRat u := by
  funext i
  simp [projRat, vertical, (Fin.castSucc_lt_last i).ne]

variable {m : ℕ} {S : SimplicialFan (m + 1)} {Δ₀ Δ Δ' : RegularFan m} {F : (Fin (m + 1) → ℚ) → ℚ} {a : ℚ}

theorem sliceFunction_le_on_piece (hΔ : Δ.IsRefinement Δ₀) (hc : IsToricCobordism S Δ Δ') (hF : IsProjectiveToricCobordism S Δ₀ F) (hw : ¬ IsWallValue S F a)
    {σ₀ : Finset (Fin m → ℤ)} (hσ₀ : σ₀ ∈ Δ₀.cones) {σt : Finset (Fin (m + 1) → ℤ)} (hσt : σt ∈ S.cones)
    (hi : ProjectionIndependent σt) (htop : rationalCone σt ⊆ fiberMaxLocus S F a) (hsub : projRat '' rationalCone σt ⊆ rationalCone σ₀)
    (hcard : σt.card = σ₀.card) :
    ∃ L : (Fin m → ℚ) →ₗ[ℚ] ℚ, ∀ x ∈ rationalCone σ₀,
      sliceFunction S F a x ≤ L x ∧ (sliceFunction S F a x = L x ↔ x ∈ projRat '' rationalCone σt) := by
  classical
  obtain ⟨L, hLv⟩ := exists_linearMap_projection_eq hi (fun v => heightShiftedFunction F a (toRatVec v))
  obtain ⟨ℓ, hℓ⟩ := hF.linear_on_cones σt hσt
  have hL : ∀ y ∈ rationalCone σt, L (projRat y) = heightShiftedFunction F a y := by
    intro y hy
    obtain ⟨c, -, hyc⟩ := mem_cone.1 hy
    rw [heightShiftedFunction_eq_on_cone hℓ hy, hyc, linearMap_projection_sum hLv c, map_sum, height_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [heightShiftedFunction_eq_on_cone hℓ (cast_mem_cone hv), map_smul, height_smul, smul_eq_mul]
    ring
  refine ⟨L, fun z hz => ⟨sliceFunction_le hΔ hc hF hw hi htop hσ₀ hsub hcard hL hz, ?_⟩⟩
  constructor
  · intro heq
    rcases σ₀.eq_empty_or_nonempty with h0 | hne
    · subst h0
      rw [cone_empty] at hz
      have hz0 : z = 0 := hz
      subst hz0
      exact ⟨0, zero_mem_cone _, by funext i; rfl⟩
    obtain ⟨x, hxM, hxz⟩ := exists_mem_upperBoundary_of_mem_cone hΔ hc hF hw hσ₀ hz
    have hxS : x ∈ S.support := (mem_upperBoundary.1 hxM).1
    have hxp : projRat x ∈ rationalCone σ₀ := by rw [hxz]; exact hz
    have hsx : heightShiftedFunction F a x = L z := by
      rw [← heq, ← hxz, sliceFunction_of_mem_upperBoundary hc hF hw hxM]
    obtain ⟨e, hze⟩ := exists_projection_sum_eq hi hσ₀ hsub hcard hz
    obtain ⟨xh, hxh⟩ : ∃ xh : Fin (m + 1) → ℚ, xh = ∑ v ∈ σt, e v • toRatVec v := ⟨_, rfl⟩
    obtain ⟨y0, hy0⟩ : ∃ y0 : Fin (m + 1) → ℚ, y0 = ∑ v ∈ σt, (fun _ => (1 : ℚ)) v • toRatVec v := ⟨_, rfl⟩
    rw [← hxh] at hze
    have hy0c : y0 ∈ rationalCone σt := mem_cone.2 ⟨fun _ => 1, fun _ => zero_le_one, hy0⟩
    have hy0S : y0 ∈ S.support := (mem_upperBoundary.1 (htop hy0c)).1
    have hy0p : projRat y0 ∈ rationalCone σ₀ := hsub ⟨y0, hy0c, rfl⟩
    have hS : 0 ≤ ∑ v ∈ σt, |e v| := Finset.sum_nonneg fun v _ => abs_nonneg _
    obtain ⟨t, ht⟩ : ∃ t : ℚ, t = 1 / (1 + ∑ v ∈ σt, |e v|) := ⟨_, rfl⟩
    have ht0 : 0 < t := by rw [ht]; exact div_pos one_pos (by linarith)
    have h3 : t + t * ∑ v ∈ σt, |e v| = 1 := by
      rw [ht]; field_simp
    have ht1 : t ≤ 1 := by nlinarith
    have hd0 : ∀ v ∈ σt, 0 ≤ (1 - t) + t * e v := by
      intro v hv
      have h1 : |e v| ≤ ∑ w ∈ σt, |e w| :=
        Finset.single_le_sum (f := fun w => |e w|) (fun w _ => abs_nonneg _) hv
      have h2 : -|e v| ≤ e v := neg_abs_le _
      nlinarith [mul_le_mul_of_nonneg_left h1 ht0.le, mul_le_mul_of_nonneg_left h2 ht0.le]
    obtain ⟨y', hy'⟩ : ∃ y' : Fin (m + 1) → ℚ, y' = ∑ v ∈ σt, ((1 - t) + t * e v) • toRatVec v := ⟨_, rfl⟩
    have hy'c : y' ∈ rationalCone σt := by
      refine mem_cone.2 ⟨fun v => max ((1 - t) + t * e v) 0, fun v => le_max_right _ _, ?_⟩
      rw [hy']
      exact Finset.sum_congr rfl fun v hv => by dsimp only; rw [max_eq_left (hd0 v hv)]
    have hy'eq : y' = (1 - t) • y0 + t • xh := by
      rw [hy', hy0, hxh, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [smul_smul, smul_smul, ← add_smul]
      congr 1
      ring
    obtain ⟨hxtS, hxtp, hconc⟩ :=
      heightShiftedFunction_concave a hc hF hσ₀ hxS hxp hy0S hy0p ht0.le ht1
    have hpxt : projRat (t • x + (1 - t) • y0) = t • z + (1 - t) • projRat y0 := by
      rw [projection_add, projection_smul, projection_smul, hxz]
    have hLxt : L (projRat (t • x + (1 - t) • y0)) ≤ heightShiftedFunction F a (t • x + (1 - t) • y0) := by
      rw [hpxt, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hsx, hL y0 hy0c]
      exact hconc
    have hxtM : t • x + (1 - t) • y0 ∈ fiberMaxLocus S F a := by
      refine mem_upperBoundary.2 ⟨hxtS, fun y hyS hyp => ?_⟩
      calc heightShiftedFunction F a y ≤ sliceFunction S F a (projRat y) := le_sliceFunction hc hF hw hyS
        _ = sliceFunction S F a (projRat (t • x + (1 - t) • y0)) := by rw [hyp]
        _ ≤ L (projRat (t • x + (1 - t) • y0)) := sliceFunction_le hΔ hc hF hw hi htop hσ₀ hsub hcard hL hxtp
        _ ≤ _ := hLxt
    have hproj : projRat (t • x + (1 - t) • y0) = projRat y' := by
      rw [hpxt, hy'eq, projection_add, projection_smul, projection_smul, ← hze, add_comm]
    have huniq := upperBoundary_unique hc hF hw hxtM (htop hy'c) hproj
    rw [hy'eq, add_comm ((1 - t) • y0)] at huniq
    have hxeq : x = xh := smul_right_injective (Fin (m + 1) → ℚ) ht0.ne' (add_right_cancel huniq)
    obtain ⟨σ', hσ', hss, hproj', hcard'⟩ := hF.exists_full_cone_over σ₀ hσ₀ hne σt hσt hsub
    obtain ⟨ℓs, hℓs⟩ := hF.supporting_linear σ₀ hσ₀ σ' hσ' hproj' hcard'
    have hFv : ∀ v ∈ σt, F (toRatVec v) = ℓs (toRatVec v) := by
      intro v hv
      have hvc : toRatVec v ∈ rationalCone σt := cast_mem_cone hv
      exact ((hℓs _ (mem_upperBoundary.1 (htop hvc)).1 (hsub ⟨_, hvc, rfl⟩)).2).2 (cast_mem_cone (hss hv))
    have hFx : F x = ℓs x := by
      have e1 : F x = heightShiftedFunction F a x + a * heightCoord x := by
        unfold heightShiftedFunction; ring
      rw [e1, hsx, hze, hxeq, hxh, linearMap_projection_sum hLv e, map_sum, height_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [map_smul, height_smul, smul_eq_mul, ← hFv v hv]
      unfold heightShiftedFunction
      ring
    have hxσ' : x ∈ rationalCone σ' := ((hℓs x hxS hxp).2).1 hFx
    obtain ⟨c, hc0, hxc⟩ := mem_cone.1 hxσ'
    have hxh' : xh = ∑ u ∈ σ', (if u ∈ σt then e u else 0) • toRatVec u := by
      rw [hxh]
      rw [← Finset.sum_subset hss (fun u _ hu => by simp [hu])]
      exact Finset.sum_congr rfl fun v hv => by rw [if_pos hv]
    have hcoef := coeff_eq_of_linearIndependent (S.linearIndependent σ' hσ') c (fun u => if u ∈ σt then e u else 0)
      (by rw [← hxc, hxeq, hxh'])
    have he0 : ∀ v ∈ σt, 0 ≤ e v := by
      intro v hv
      have := hcoef v (hss hv)
      simp only [if_pos hv] at this
      rw [← this]; exact hc0 v
    refine ⟨xh, mem_cone.2 ⟨fun v => max (e v) 0, fun v => le_max_right _ _, ?_⟩, hze.symm⟩
    rw [hxh]
    exact Finset.sum_congr rfl fun v hv => by dsimp only; rw [max_eq_left (he0 v hv)]
  · rintro ⟨y, hy, rfl⟩
    rw [sliceFunction_of_mem_upperBoundary hc hF hw (htop hy), hL y hy]

end Desingularization.WeakFactorization.Fans.CobordismSlice
