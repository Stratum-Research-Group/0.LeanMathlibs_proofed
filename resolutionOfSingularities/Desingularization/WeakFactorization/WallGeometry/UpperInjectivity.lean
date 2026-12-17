import Desingularization.WeakFactorization.WallGeometry.VerticalSegments
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.WallGeometry
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

theorem eq_of_isPrimitive_of_smul_eq {d : ℕ} {u v : Fin d → ℤ} (hu : IsPrimitive u) (hv : IsPrimitive v) {a b : ℤ} (ha : 0 < a)
    (hb : 0 < b) (h : a • u = b • v) : u = v := by
  have hga : Finset.univ.gcd (a • u) = a := by
    have e : a • u = fun i => a * u i := by funext i; simp
    rw [e, Finset.gcd_mul_left, Int.normalize_of_nonneg ha.le, show Finset.univ.gcd u = 1 from hu, mul_one]
  have hgb : Finset.univ.gcd (b • v) = b := by
    have e : b • v = fun i => b * v i := by funext i; simp
    rw [e, Finset.gcd_mul_left, Int.normalize_of_nonneg hb.le, show Finset.univ.gcd v = 1 from hv, mul_one]
  have hab : a = b := by rw [← hga, ← hgb, h]
  subst hab
  exact smul_right_injective _ ha.ne' h

variable {m : ℕ}

private lemma gcd_projInt_pos {η : Finset (Fin (m + 1) → ℤ)} (hPI : ProjectionIndependent η)
    {u : Fin (m + 1) → ℤ} (hu : u ∈ η) : 0 < Finset.univ.gcd (projInt u) := by
  have hne : projRat (toRatVec u) ≠ 0 := by
    have := hPI.ne_zero ⟨u, hu⟩
    simpa using this
  have hnn : 0 ≤ Finset.univ.gcd (projInt u) := Int.nonneg_of_normalize_eq_self Finset.normalize_gcd
  refine lt_of_le_of_ne hnn (fun h0 => hne ?_)
  have h0' := (Finset.gcd_eq_zero_iff).1 h0.symm
  funext i
  have := h0' i (Finset.mem_univ _)
  simp only [projInt] at this
  simp [projRat, toRatVec, this]

private lemma toRatVec_mem_rationalCone {η : Finset (Fin (m + 1) → ℤ)} {u : Fin (m + 1) → ℤ} (hu : u ∈ η) :
    toRatVec u ∈ rationalCone η := by
  refine ⟨fun v => if v = u then 1 else 0, fun v => by dsimp only; split_ifs <;> norm_num, ?_⟩
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single u (fun b _ hb => by simp [hb]) (fun h => absurd hu h)]
  simp [toRatVec]

theorem scaled_generator_mem_upper {S : SimplicialFan (m + 1)} {F : (Fin (m + 1) → ℚ) → ℚ} {Δ₀ : RegularFan m} (hF : IsProjectiveToricCobordism S Δ₀ F) {t : ℚ}
    {η : Finset (Fin (m + 1) → ℤ)} (hη : IsUpperCone S F t η) {u : Fin (m + 1) → ℤ} (hu : u ∈ η) :
    (CobordismSlice.projectionContent u)⁻¹ • toRatVec u ∈ fiberMaxLocus S F t ∧ projRat ((CobordismSlice.projectionContent u)⁻¹ • toRatVec u) = toRatVec (CobordismSlice.primitiveProjection u) := by
  obtain ⟨-, hPI, hsub⟩ := hη
  have hg := gcd_projInt_pos hPI hu
  have hc : (0 : ℚ) < CobordismSlice.projectionContent u := by
    rw [CobordismSlice.projectionContent]
    exact_mod_cast hg
  refine ⟨smul_mem_upper hF (hsub (toRatVec_mem_rationalCone hu)) (inv_pos.2 hc), ?_⟩
  funext i
  simp only [projRat, toRatVec, Pi.smul_apply, smul_eq_mul, CobordismSlice.primitiveProjection, primitivePart,
    CobordismSlice.projectionContent]
  rw [Int.cast_div (Finset.gcd_dvd (Finset.mem_univ i)) (by exact_mod_cast hg.ne')]
  simp only [projInt]
  ring

private lemma projRat_smul' (c : ℚ) (x : Fin (m + 1) → ℚ) : projRat (c • x) = c • projRat x := by
  funext i
  simp [projRat]

private lemma smul_mem_rationalCone' {d : ℕ} {σ : Finset (Fin d → ℤ)} {x : Fin d → ℚ} (hx : x ∈ rationalCone σ)
    {c : ℚ} (hc : 0 ≤ c) : c • x ∈ rationalCone σ := by
  obtain ⟨f, hf, rfl⟩ := hx
  refine ⟨fun v => c * f v, fun v => mul_nonneg hc (hf v), ?_⟩
  rw [Finset.smul_sum]
  simp [smul_smul]

private lemma rationalCone_mono' {d : ℕ} {κ η : Finset (Fin d → ℤ)} (h : κ ⊆ η) : rationalCone κ ⊆ rationalCone η := by
  rintro x ⟨f, hf, rfl⟩
  refine ⟨fun v => if v ∈ κ then f v else 0, fun v => by dsimp only; split_ifs <;> simp [hf], ?_⟩
  symm
  rw [← Finset.sum_subset h (fun v _ hv => by simp [hv])]
  exact Finset.sum_congr rfl (fun v hv => by simp [hv])

private lemma eq_add_smul_vertical_of_projRat_eq {x y : Fin (m + 1) → ℚ} (h : projRat y = projRat x) :
    y = x + (heightCoord y - heightCoord x) • vertical := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [heightCoord, vertical]
  | cast j =>
    have hj := congrFun h j
    simp only [projRat] at hj
    simp [vertical, hj, Fin.castSucc_ne_last]

private lemma not_projectionIndependent_of_vertical {η : Finset (Fin (m + 1) → ℤ)} {x : Fin (m + 1) → ℚ} {s : ℚ}
    (hs : s ≠ 0) (hx : x ∈ rationalCone η) (hxs : x + s • vertical ∈ rationalCone η) : ¬ ProjectionIndependent η := by
  intro hPI
  obtain ⟨c, -, hc⟩ := hx
  obtain ⟨d, -, hd⟩ := hxs
  rw [ProjectionIndependent, Fintype.linearIndependent_iff] at hPI
  have key := hPI (fun w => d w - c w) (by
    funext j
    have e1 := congrFun hd j.castSucc
    have e2 := congrFun hc j.castSucc
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, vertical, Fin.castSucc_ne_last, ne_eq,
      not_false_eq_true, Pi.single_eq_of_ne, mul_zero, add_zero] at e1 e2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, projRat, toRatVec, Pi.zero_apply]
    refine (Finset.sum_coe_sort η (fun w => (d w - c w) * (w j.castSucc : ℚ))).trans ?_
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [← e1, ← e2, sub_self])
  have hl := congrFun hd (Fin.last m)
  have hl2 := congrFun hc (Fin.last m)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, vertical, Pi.single_eq_same, mul_one] at hl hl2
  have hsum : ∑ w ∈ η, d w * (w (Fin.last m) : ℚ) = ∑ w ∈ η, c w * (w (Fin.last m) : ℚ) :=
    Finset.sum_congr rfl (fun w hw => by rw [sub_eq_zero.1 (key ⟨w, hw⟩)])
  apply hs
  linarith

private lemma isWallValue_of_vertical_in_cone {S : SimplicialFan (m + 1)} {F : (Fin (m + 1) → ℚ) → ℚ}
    {η : Finset (Fin (m + 1) → ℤ)} (hη : η ∈ S.cones) {x : Fin (m + 1) → ℚ} {s : ℚ} (hs : s ≠ 0)
    (hx : x ∈ rationalCone η) (hxs : x + s • vertical ∈ rationalCone η) {ℓ : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ}
    (hℓ : LinearOnCone F η ℓ) : IsWallValue S F (ℓ vertical) := by
  obtain ⟨κ, ⟨hκη, hκ⟩, hmin⟩ := WellFounded.has_min wellFounded_lt
    {κ : Finset (Fin (m + 1) → ℤ) | κ ⊆ η ∧ ¬ ProjectionIndependent κ}
    ⟨η, subset_rfl, not_projectionIndependent_of_vertical hs hx hxs⟩
  refine ⟨κ, ℓ, ⟨S.2 η hη κ hκη, hκ, fun τ hτ => ?_⟩, fun y hy => hℓ y (rationalCone_mono' hκη hy), rfl⟩
  by_contra hτ'
  exact hmin τ ⟨hτ.subset.trans hκη, hτ'⟩ hτ

private lemma convex_comb_le_apply {S : SimplicialFan (m + 1)} {Δ₀ Δ Δ' : RegularFan m} {F : (Fin (m + 1) → ℚ) → ℚ}
    (hc : IsToricCobordism S Δ Δ') (hF : IsProjectiveToricCobordism S Δ₀ F) {σ₀ : Finset (Fin m → ℤ)}
    (h0 : σ₀ ∈ Δ₀.cones) {a b : Fin (m + 1) → ℚ} (ha : a ∈ S.support) (hap : projRat a ∈ rationalCone σ₀)
    (hb : b ∈ S.support) (hbp : projRat b ∈ rationalCone σ₀) {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 - r) * F a + r * F b ≤ F ((1 - r) • a + r • b) := by
  have h1r : 0 ≤ 1 - r := sub_nonneg.2 hr1
  have h := add_le_apply_add hc hF h0 (smul_mem_support ha h1r)
    (by rw [projRat_smul']; exact smul_mem_rationalCone' hap h1r) (smul_mem_support hb hr0)
    (by rw [projRat_smul']; exact smul_mem_rationalCone' hbp hr0)
  rwa [apply_smul_of_projective hF ha h1r, apply_smul_of_projective hF hb hr0] at h

theorem upper_injective : UpperInjective := by
  intro m Δ₀ Δ Δ' S F t hc hF hw η₁ η₂ u v h1 h2 hu hv hp
  obtain ⟨hU1, hP1⟩ := scaled_generator_mem_upper hF h1 hu
  obtain ⟨hU2, hP2⟩ := scaled_generator_mem_upper hF h2 hv
  generalize hxdef : (CobordismSlice.projectionContent u)⁻¹ • toRatVec u = x at hU1 hP1
  generalize hydef : (CobordismSlice.projectionContent v)⁻¹ • toRatVec v = y at hU2 hP2
  have hxy : projRat y = projRat x := by
    rw [hP1, hP2]
    simp only [CobordismSlice.primitiveProjection, hp]
  have key : x = y := by
    by_contra hne
    have hy_eq := eq_add_smul_vertical_of_projRat_eq hxy
    generalize hsdef : heightCoord y - heightCoord x = s at hy_eq
    have hs : s ≠ 0 := by
      intro h0
      apply hne
      rw [hy_eq, h0, zero_smul, add_zero]
    have hhy : heightCoord y = heightCoord x + s := by rw [← hsdef]; ring
    have gxy : F y - t * heightCoord y ≤ F x - t * heightCoord x := hU1.2 y hU2.1 hxy
    have gyx : F x - t * heightCoord x ≤ F y - t * heightCoord y := hU2.2 x hU1.1 hxy.symm
    have hxS := hU1.1
    simp only [SimplicialFan.support, Set.mem_iUnion] at hxS
    obtain ⟨σ, hσ, hxσ⟩ := hxS
    obtain ⟨σ₀, h0, hsub⟩ := hF.1 σ hσ
    have hxp : projRat x ∈ rationalCone σ₀ := hsub ⟨x, hxσ, rfl⟩
    have hyp : projRat y ∈ rationalCone σ₀ := hxy ▸ hxp
    have hcomb : ∀ r : ℚ, (1 - r) • x + r • y = x + r • (s • vertical) := by
      intro r
      rw [hy_eq]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hseg : ∀ r : ℚ, 0 ≤ r → r ≤ 1 → x + r • (s • vertical) ∈ S.support := by
      intro r hr0 hr1
      have hmem := hF.5 σ₀ h0 ⟨hU1.1, hxp⟩ ⟨hU2.1, hyp⟩ (sub_nonneg.2 hr1) hr0 (by ring)
      rw [hcomb r] at hmem
      exact hmem.1
    obtain ⟨η, hη, r, hr0, hr1, hxη, hxrη⟩ := exists_cone_containing_segment (S := S) one_pos hseg
    rw [smul_smul] at hxrη
    obtain ⟨ℓ, hℓ⟩ := hF.2 η hη
    have hz := convex_comb_le_apply hc hF h0 hU1.1 hxp hU2.1 hyp hr0.le hr1
    rw [hcomb r, smul_smul] at hz
    have hzS : x + (r * s) • vertical ∈ S.support := by
      have := hseg r hr0.le hr1
      rwa [smul_smul] at this
    have hzmax := hU1.2 _ hzS (projection_add_smul_vertical x (r * s))
    rw [height_add_smul_vertical] at hzmax
    have hFx := hℓ x hxη
    have hFz := hℓ _ hxrη
    rw [map_add, map_smul, smul_eq_mul] at hFz
    have hprod : r * s * (ℓ vertical - t) = 0 := by
      rw [hFz, hFx] at hzmax hz
      rw [hFx] at gxy gyx
      rw [hhy] at gxy gyx
      nlinarith
    have hLt : ℓ vertical = t := by
      rcases mul_eq_zero.1 hprod with h | h
      · exact absurd h (mul_ne_zero hr0.ne' hs)
      · linarith
    exact hw (hLt ▸ isWallValue_of_vertical_in_cone hη (mul_ne_zero hr0.ne' hs) hxη hxrη hℓ)
  subst hxdef hydef
  have hgu := gcd_projInt_pos h1.2.1 hu
  have hgv := gcd_projInt_pos h2.2.1 hv
  have hsm : (Finset.univ.gcd (projInt v)) • u = (Finset.univ.gcd (projInt u)) • v := by
    funext i
    have hi := congrFun key i
    simp only [Pi.smul_apply, smul_eq_mul, toRatVec, CobordismSlice.projectionContent] at hi
    have hu' : ((Finset.univ.gcd (projInt u) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hgu.ne'
    have hv' : ((Finset.univ.gcd (projInt v) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hgv.ne'
    field_simp at hi
    simp only [Pi.smul_apply, smul_eq_mul]
    exact_mod_cast (by linarith : ((Finset.univ.gcd (projInt v) : ℤ) : ℚ) * (u i : ℚ) = ((Finset.univ.gcd (projInt u) : ℤ) : ℚ) * (v i : ℚ))
  exact eq_of_isPrimitive_of_smul_eq (S.4 _ h1.1 u hu) (S.4 _ h2.1 v hv) hgv hgu hsm

end Desingularization.WeakFactorization.WallGeometry

namespace Desingularization.WeakFactorization.Fans

theorem upper_injective : UpperInjective := by
  exact Desingularization.WeakFactorization.WallGeometry.upper_injective

end Desingularization.WeakFactorization.Fans
