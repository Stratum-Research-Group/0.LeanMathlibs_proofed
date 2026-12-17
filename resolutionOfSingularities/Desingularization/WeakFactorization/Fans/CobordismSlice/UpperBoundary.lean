import Desingularization.WeakFactorization.Fans.CobordismSlice.HeightShift
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.CobordismSlice
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

variable {m : ℕ} {S : SimplicialFan (m + 1)} {Δ₀ Δ Δ' : RegularFan m} {F : (Fin (m + 1) → ℚ) → ℚ} {a : ℚ}

theorem mem_upperBoundary {x : Fin (m + 1) → ℚ} :
    x ∈ fiberMaxLocus S F a ↔ x ∈ S.support ∧ ∀ y ∈ S.support, projRat y = projRat x → heightShiftedFunction F a y ≤ heightShiftedFunction F a x := by
  exact Iff.rfl

theorem heightShiftedFunction_eq_on_cone {τ : Finset (Fin (m + 1) → ℤ)} {ℓ : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ} (hℓ : LinearOnCone F τ ℓ)
    {y : Fin (m + 1) → ℚ} (hy : y ∈ rationalCone τ) : heightShiftedFunction F a y = ℓ y - a * heightCoord y := by
  show F y - a * heightCoord y = _
  rw [hℓ y hy]

theorem exists_face_subset_upperBoundary (hc : IsToricCobordism S Δ Δ') (hF : IsProjectiveToricCobordism S Δ₀ F) (hw : ¬ IsWallValue S F a) {x : Fin (m + 1) → ℚ}
    (hx : x ∈ fiberMaxLocus S F a) : ∃ τ ∈ S.cones, ProjectionIndependent τ ∧ x ∈ rationalCone τ ∧ rationalCone τ ⊆ fiberMaxLocus S F a := by
  obtain ⟨hxS, hxmax⟩ := (mem_upperBoundary).1 hx
  obtain ⟨σ, hσS, hxσ⟩ := mem_support.1 hxS
  obtain ⟨τ, hτσ, c, hc0, hcpos, hxsum⟩ := exists_face_pos_coefficients hxσ
  have hτS : τ ∈ S.cones := S.subset_mem σ hσS τ hτσ
  obtain ⟨ℓ, hℓ⟩ := hF.linear_on_cones τ hτS
  have hxτ : x ∈ rationalCone τ := mem_cone.2 ⟨c, hc0, hxsum⟩
  have hτsupp : ∀ y ∈ rationalCone τ, y ∈ S.support := fun y hy => mem_support.2 ⟨τ, hτS, hy⟩
  have hPI : ProjectionIndependent τ := by
    by_contra hnot
    obtain ⟨e, he⟩ := vertical_mem_span hτS hnot
    obtain ⟨ε, hε, hεmem⟩ := exists_pos_add_smul_mem_cone c e hcpos
    have hne : ℓ vertical ≠ a := vertical_slope_ne hw hτS hnot hℓ
    have key : ∀ t : ℚ, |t| ≤ ε → t * (ℓ vertical - a) ≤ 0 := by
      intro t ht
      have hmem : x + t • vertical ∈ rationalCone τ := by
        have h1 := hεmem t ht
        rw [← hxsum, ← he] at h1
        exact h1
      have hle := hxmax (x + t • vertical) (hτsupp _ hmem)
        (by rw [projection_add, projection_smul, projection_vertical, smul_zero, add_zero])
      rw [heightShiftedFunction_eq_on_cone hℓ hmem, heightShiftedFunction_eq_on_cone hℓ hxτ] at hle
      rw [map_add, map_smul, height_add, height_smul, height_vertical, smul_eq_mul] at hle
      nlinarith [hle]
    rcases lt_or_gt_of_ne hne with h | h
    · have h2 := key (-ε) (by rw [abs_neg, abs_of_pos hε])
      nlinarith
    · have h2 := key ε (by rw [abs_of_pos hε])
      nlinarith
  obtain ⟨σ₀, hσ₀, hτσ₀⟩ := hF.lies_over τ hτS
  refine ⟨τ, hτS, hPI, hxτ, ?_⟩
  intro y hy
  refine (mem_upperBoundary).2 ⟨hτsupp _ hy, ?_⟩
  intro z hz hzy
  obtain ⟨d, hd0, hdsum⟩ := mem_cone.1 hy
  obtain ⟨ε, hε, hεmem⟩ := exists_pos_add_smul_mem_cone c (fun v => -d v) hcpos
  obtain ⟨s, hs⟩ : ∃ s : ℚ, s = min ε (1 / 2) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact lt_min hε (by norm_num)
  have hs1 : s < 1 := by rw [hs]; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hsε : |s| ≤ ε := by rw [abs_of_pos hs0, hs]; exact min_le_left _ _
  have hxsy : x - s • y ∈ rationalCone τ := by
    have h1 := hεmem s hsε
    have e1 : ∑ v ∈ τ, c v • toRatVec v + s • ∑ v ∈ τ, (fun v => -d v) v • toRatVec v
        = x - s • y := by
      rw [← hxsum, hdsum]
      simp only [neg_smul, Finset.sum_neg_distrib, smul_neg, sub_eq_add_neg]
    rwa [e1] at h1
  obtain ⟨u, hu⟩ : ∃ u : Fin (m + 1) → ℚ, u = (1 - s)⁻¹ • (x - s • y) := ⟨_, rfl⟩
  have hu1 : (1 - s) ≠ 0 := by linarith
  have huτ : u ∈ rationalCone τ := by
    rw [hu]; exact smul_mem_cone hxsy (inv_nonneg.2 (by linarith))
  have hxu : x = s • y + (1 - s) • u := by
    rw [hu, smul_smul, mul_inv_cancel₀ hu1, one_smul]
    abel
  have hpz : projRat z ∈ rationalCone σ₀ := hτσ₀ ⟨y, hy, hzy.symm⟩
  have hpu : projRat u ∈ rationalCone σ₀ := hτσ₀ ⟨u, huτ, rfl⟩
  obtain ⟨hwS, -, hconc⟩ :=
    heightShiftedFunction_concave a hc hF hσ₀ hz hpz (hτsupp _ huτ) hpu hs0.le hs1.le
  have hpw : projRat (s • z + (1 - s) • u) = projRat x := by
    rw [hxu]
    simp only [projection_add, projection_smul, hzy]
  have hmax := hxmax _ hwS hpw
  have hGx : heightShiftedFunction F a x
      = s * heightShiftedFunction F a y + (1 - s) * heightShiftedFunction F a u := by
    rw [heightShiftedFunction_eq_on_cone hℓ hxτ, heightShiftedFunction_eq_on_cone hℓ hy,
      heightShiftedFunction_eq_on_cone hℓ huτ, hxu, map_add, map_smul, map_smul, height_add,
      height_smul, height_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hsz : s * heightShiftedFunction F a z ≤ s * heightShiftedFunction F a y := by linarith
  exact le_of_mul_le_mul_left hsz hs0

private lemma eq_of_mem_cone_of_projRat_eq {τ : Finset (Fin (m + 1) → ℤ)} (hτ : ProjectionIndependent τ)
    {y z : Fin (m + 1) → ℚ} (hy : y ∈ rationalCone τ) (hz : z ∈ rationalCone τ)
    (h : projRat y = projRat z) : y = z := by
  obtain ⟨c, -, rfl⟩ := mem_cone.1 hy
  obtain ⟨c', -, rfl⟩ := mem_cone.1 hz
  exact sum_eq_of_projection_eq hτ c c' h

theorem upperBoundary_unique (hc : IsToricCobordism S Δ Δ') (hF : IsProjectiveToricCobordism S Δ₀ F) (hw : ¬ IsWallValue S F a)
    {x x' : Fin (m + 1) → ℚ} (hx : x ∈ fiberMaxLocus S F a) (hx' : x' ∈ fiberMaxLocus S F a) (he : projRat x = projRat x') : x = x' := by
  by_contra hne
  have hxm := (mem_upperBoundary).1 hx
  have hxm' := (mem_upperBoundary).1 hx'
  obtain ⟨σ, hσS, hxσ⟩ := mem_support.1 hxm.1
  obtain ⟨σ₀, hσ₀, hσσ₀⟩ := hF.lies_over σ hσS
  have hpx : projRat x ∈ rationalCone σ₀ := hσσ₀ ⟨x, hxσ, rfl⟩
  have hpx' : projRat x' ∈ rationalCone σ₀ := he ▸ hpx
  have hGeq : heightShiftedFunction F a x' = heightShiftedFunction F a x :=
    le_antisymm (hxm.2 x' hxm'.1 he.symm) (hxm'.2 x hxm.1 he)
  obtain ⟨t, htdef⟩ : ∃ t : ℕ → ℚ, ∀ k, t k = 1 / ((k : ℚ) + 1) := ⟨_, fun _ => rfl⟩
  have ht0 : ∀ k, 0 ≤ t k := fun k => by rw [htdef]; positivity
  have ht1 : ∀ k, t k ≤ 1 := fun k => by
    rw [htdef, div_le_one (by positivity)]
    have : (0 : ℚ) ≤ k := Nat.cast_nonneg k
    linarith
  obtain ⟨y, hydef⟩ : ∃ y : ℕ → Fin (m + 1) → ℚ, ∀ k, y k = t k • x' + (1 - t k) • x :=
    ⟨_, fun _ => rfl⟩
  have hpy : ∀ k, projRat (y k) = projRat x := by
    intro k
    rw [hydef, projection_add, projection_smul, projection_smul, ← he, ← add_smul]
    simp
  have hy : ∀ k, y k ∈ fiberMaxLocus S F a := by
    intro k
    obtain ⟨hyS, -, hconc⟩ :=
      heightShiftedFunction_concave a hc hF hσ₀ hxm'.1 hpx' hxm.1 hpx (ht0 k) (ht1 k)
    rw [← hydef] at hyS hconc
    refine (mem_upperBoundary).2 ⟨hyS, fun z hz hzy => ?_⟩
    have h1 := hxm.2 z hz (hzy.trans (hpy k))
    rw [hGeq] at hconc
    have e : t k * heightShiftedFunction F a x + (1 - t k) * heightShiftedFunction F a x
        = heightShiftedFunction F a x := by ring
    linarith
  have H : ∀ k, ∃ τ ∈ S.cones, ProjectionIndependent τ ∧ y k ∈ rationalCone τ := by
    intro k
    obtain ⟨τ, hτS, hτPI, hyτ, -⟩ := exists_face_subset_upperBoundary hc hF hw (hy k)
    exact ⟨τ, hτS, hτPI, hyτ⟩
  choose τ hτS hτPI hyτ using H
  obtain ⟨k, j, hkj, hfeq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun k => (⟨τ k, hτS k⟩ : {σ // σ ∈ S.cones}))
  have hτeq : τ j = τ k := (congrArg Subtype.val hfeq).symm
  have hyj : y j ∈ rationalCone (τ k) := hτeq ▸ hyτ j
  have hyeq : y k = y j :=
    eq_of_mem_cone_of_projRat_eq (hτPI k) (hyτ k) hyj ((hpy k).trans (hpy j).symm)
  have h0 : (t k - t j) • (x' - x) = y k - y j := by
    rw [hydef, hydef]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hyeq, sub_self] at h0
  rcases smul_eq_zero.1 h0 with h | h
  · rw [sub_eq_zero, htdef, htdef] at h
    exact hkj (by simpa using h)
  · exact hne (sub_eq_zero.1 h).symm

end Desingularization.WeakFactorization.Fans.CobordismSlice
