import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SeenMonomiallyUnitIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms Set
open Classical
universe u

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isSeenMonomiallyAt_idealAdd (hP : ValuativePointProperties k) (hM : ModelProperties k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) {s : IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s)
    (a b : IdealSheaf k K) {w : LocalSeminorm k K} (hw : w ∈ F.normSphere) (ha : IsCoherentIdeal F.X a) (hb : IsCoherentIdeal F.X b)
    (hsa : IsSeenMonomiallyAt F s a w) (hsb : IsSeenMonomiallyAt F s b w) : IsSeenMonomiallyAt F s (idealAdd a b) w := by
  obtain ⟨R, hR, hc, Ta, hTa, hpa, hva⟩ := hsa
  obtain ⟨R', hR', hc', Tb, hTb, hpb, hvb⟩ := hsb
  obtain rfl := eq_of_isCentredAt_of_mem_blowupLogRegularLocus hP hM F hs hR hR' hc hc'
  refine ⟨R, hR, hc, Ta ∪ Tb, ?_, ?_, ?_⟩
  · rw [Finset.coe_union]
    exact union_subset hTa hTb
  · refine spanIn_subset_spanIn_of_le le_rfl ?_
    rintro f ⟨R0, hR0, hd, hf⟩
    refine spanIn_subset_spanIn_of_le hd.1 ?_ hf
    rintro x (hx | hx)
    · exact spanIn_subset_spanIn_of_le le_rfl
        (fun y hy => Submodule.subset_span (by rw [Finset.coe_union]; exact Or.inl hy))
        (hpa (mem_pullback_of_dominates hR0 hd hx))
    · exact spanIn_subset_spanIn_of_le le_rfl
        (fun y hy => Submodule.subset_span (by rw [Finset.coe_union]; exact Or.inr hy))
        (hpb (mem_pullback_of_dominates hR0 hd hx))
  · intro m hm
    rw [(idealNorm_mul_add_pow_and_le_one hP F ha hb hw).2.1]
    rcases Finset.mem_union.1 hm with hm | hm
    · exact le_trans (hva m hm) (le_max_left _ _)
    · exact le_trans (hvb m hm) (le_max_right _ _)

theorem isSeenMonomiallyAt_idealMul (hP : ValuativePointProperties k) (hM : ModelProperties k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) {s : IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s)
    (a b : IdealSheaf k K) {w : LocalSeminorm k K} (hw : w ∈ F.normSphere) (ha : IsCoherentIdeal F.X a) (hb : IsCoherentIdeal F.X b)
    (hsa : IsSeenMonomiallyAt F s a w) (hsb : IsSeenMonomiallyAt F s b w) : IsSeenMonomiallyAt F s (idealMul a b) w := by
  obtain ⟨R, hR, hc, Ta, hTa, hpa, hva⟩ := hsa
  obtain ⟨R', hR', hc', Tb, hTb, hpb, hvb⟩ := hsb
  obtain rfl := eq_of_isCentredAt_of_mem_blowupLogRegularLocus hP hM F hs hR hR' hc hc'
  refine ⟨R, hR, hc, Finset.image₂ (· * ·) Ta Tb, ?_, ?_, ?_⟩
  · intro m hm
    rw [Finset.coe_image₂] at hm
    obtain ⟨x, hx, y, hy, rfl⟩ := hm
    exact NormSphereGermAxioms.mul_mem_boundaryMonoid (hTa hx) (hTb hy)
  · refine spanIn_subset_spanIn_of_le le_rfl ?_
    rintro f ⟨R0, hR0, hd, hf⟩
    refine spanIn_subset_spanIn_of_le hd.1 ?_ hf
    rintro z ⟨x, hx, y, hy, rfl⟩
    have := Submodule.mul_mem_mul (M := Submodule.span R (Ta : Set K))
      (N := Submodule.span R (Tb : Set K))
      (hpa (mem_pullback_of_dominates hR0 hd hx)) (hpb (mem_pullback_of_dominates hR0 hd hy))
    rw [Submodule.span_mul_span, ← Set.image2_mul, ← Finset.coe_image₂] at this
    exact this
  · intro m hm
    rw [(idealNorm_mul_add_pow_and_le_one hP F ha hb hw).1]
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_image₂.1 hm
    have hxR : x ∈ w.R := hc.1 (hTa hx).1
    have hyR : y ∈ w.R := hc.1 (hTb hy).1
    rw [w.mul x hxR y hyR]
    exact mul_le_mul (hva x hx) (hvb y hy) (w.nonneg y) (EmptyNormSphere.idealNorm_nonneg _ _ _)

theorem isSeenMonomiallyAt_of_subset_spanIn {j : ℕ} {F : EquivariantBoundaryVariety k K j} {s J1 J2 : IdealSheaf k K} {w : LocalSeminorm k K}
    (h21 : ∀ R0 ∈ F.X, J2 R0 ⊆ spanIn R0 (J1 R0)) (h12 : ∀ R0 ∈ F.X, J1 R0 ⊆ spanIn R0 (J2 R0))
    (h2 : ∀ R0 ∈ F.X, J2 R0 ⊆ R0) (h : IsSeenMonomiallyAt F s J1 w) : IsSeenMonomiallyAt F s J2 w := by
  obtain ⟨R, hR, hc, T, hT, hp, hv⟩ := h
  refine ⟨R, hR, hc, T, hT, fun x hx => hp (pullback_subset_pullback h21 R hx), ?_⟩
  intro m hm
  exact le_trans (hv m hm) (idealNorm_le_of_subset_spanIn h2 h12 w)

theorem isSeenMonomiallyAt_idealPow_iff {j : ℕ} (F : EquivariantBoundaryVariety k K j) (s : IdealSheaf k K) {w : LocalSeminorm k K} (P : IdealSheaf k K → Prop)
    (hPpow : ∀ a n, P a → P (idealPow a n)) (hPsub : ∀ a, P a → ∀ R0 ∈ F.X, a R0 ⊆ R0)
    (hmul : ∀ a b : IdealSheaf k K, P a → P b → (IsSeenMonomiallyAt F s (idealMul a b) w ↔ IsSeenMonomiallyAt F s a w ∧ IsSeenMonomiallyAt F s b w))
    (a : IdealSheaf k K) (n : ℕ) (ha : P a) (hn : 0 < n) : IsSeenMonomiallyAt F s (idealPow a n) w ↔ IsSeenMonomiallyAt F s a w := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m with
  | zero =>
    exact ⟨isSeenMonomiallyAt_of_subset_spanIn (fun R0 _ => subset_idealPow_one a R0) (fun R0 _ => idealPow_one_subset a R0) (hPsub a ha),
      isSeenMonomiallyAt_of_subset_spanIn (fun R0 _ => idealPow_one_subset a R0) (fun R0 _ => subset_idealPow_one a R0)
        (idealPow_subset_self a (hPsub a ha) 1 one_pos)⟩
  | succ m ih =>
    rw [idealPow_add_two, hmul _ _ (hPpow a (m + 1) ha) ha, ih]
    exact and_self_iff
end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms
