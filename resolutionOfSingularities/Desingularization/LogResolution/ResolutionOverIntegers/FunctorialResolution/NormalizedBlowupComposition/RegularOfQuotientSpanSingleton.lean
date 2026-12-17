import Mathlib

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton

open IsLocalRing

theorem mk_mem_maximalIdeal_quotient_span {B : Type*} [CommRing B] [IsLocalRing B] {t : B} (ht : t ∈ maximalIdeal B)
    [IsLocalRing (B ⧸ Ideal.span {t})] {y : B} (hy : y ∈ maximalIdeal B) :
    Ideal.Quotient.mk (Ideal.span {t}) y ∈ maximalIdeal (B ⧸ Ideal.span {t}) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨z', rfl⟩ := Ideal.Quotient.mk_surjective z
  have h1 : y * z' - 1 ∈ Ideal.span {t} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hz, map_one, sub_self]
  have h2 : y * z' - 1 ∈ maximalIdeal B :=
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht)) h1
  have h3 : y * z' ∈ maximalIdeal B := Ideal.mul_mem_right _ _ hy
  have h4 : (1 : B) ∈ maximalIdeal B := by
    have := sub_mem h3 h2
    simpa using this
  exact (maximalIdeal.isMaximal B).ne_top ((Ideal.eq_top_iff_one _).mpr h4)

theorem isRegularLocalRing_of_quotient_span_singleton {B : Type*} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] {t : B}
    (ht : t ∈ maximalIdeal B) (hreg : IsSMulRegular B t)
    [IsLocalRing (B ⧸ Ideal.span {t})] (hq : IsRegularLocalRing (B ⧸ Ideal.span {t})) :
    IsRegularLocalRing B ∧ t ∉ maximalIdeal B ^ 2 := by
  classical
  have hfg : (maximalIdeal (B ⧸ Ideal.span {t})).FG := (maximalIdeal _).fg_of_isNoetherianRing
  obtain ⟨s, hsc, hsp⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank hfg
  let σ := Function.surjInv (Ideal.Quotient.mk_surjective (I := Ideal.span {t}))
  have hmk : ∀ q, Ideal.Quotient.mk (Ideal.span {t}) (σ q) = q := Function.surjInv_eq _
  let s' := s.image σ
  have himg : s'.image (Ideal.Quotient.mk (Ideal.span {t})) = s := by
    simp only [s', Finset.image_image]
    have : (Ideal.Quotient.mk (Ideal.span {t})) ∘ σ = id := funext hmk
    rw [this, Finset.image_id]
  have hs'le : Ideal.span (s' : Set B) ≤ maximalIdeal B := by
    rw [Ideal.span_le]
    intro b hb
    simp only [s', Finset.coe_image] at hb
    obtain ⟨q, hq', rfl⟩ := hb
    have hqm : q ∈ maximalIdeal (B ⧸ Ideal.span {t}) := hsp ▸ Submodule.subset_span hq'
    rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have := hu.map (Ideal.Quotient.mk (Ideal.span {t}))
    rw [hmk] at this
    exact ((IsLocalRing.mem_maximalIdeal _).mp hqm) this
  have hmeq : maximalIdeal B = Ideal.span (s' : Set B) ⊔ Ideal.span {t} := by
    apply le_antisymm
    · intro y hy
      have h1 := mk_mem_maximalIdeal_quotient_span ht hy
      have h2 : maximalIdeal (B ⧸ Ideal.span {t}) =
          Ideal.map (Ideal.Quotient.mk (Ideal.span {t})) (Ideal.span (s' : Set B)) := by
        rw [Ideal.map_span, ← Finset.coe_image, himg]
        exact hsp.symm
      rw [h2] at h1
      have h3 := Ideal.mem_comap.mpr h1
      rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker] at h3
      exact h3
    · exact sup_le hs'le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht))
  have hdim := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim hreg ht
  have hqd : ((Submodule.spanFinrank (maximalIdeal (B ⧸ Ideal.span {t})) : ℕ) : WithBot ℕ∞) =
      ringKrullDim (B ⧸ Ideal.span {t}) := hq.spanFinrank_maximalIdeal
  have hcard : s'.card ≤ s.card := Finset.card_image_le
  have hle1 : Submodule.spanFinrank (maximalIdeal B) ≤ s.card + 1 := by
    have h := Submodule.spanFinrank_span_le_ncard_of_finite (R := B)
      (s := ((insert t s' : Finset B) : Set B)) (Finset.finite_toSet _)
    have hspan : Ideal.span ((insert t s' : Finset B) : Set B) = maximalIdeal B := by
      rw [hmeq, Finset.coe_insert, Ideal.span_insert, sup_comm]
    rw [Set.ncard_coe_finset] at h
    have h' : (maximalIdeal B).spanFinrank ≤ (insert t s').card := by
      rw [← hspan]; exact h
    exact h'.trans ((Finset.card_insert_le _ _).trans (by omega))
  have hregB : IsRegularLocalRing B := by
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    rw [← hdim, ← hqd, ← hsc]
    exact_mod_cast hle1
  refine ⟨hregB, fun ht2 => ?_⟩
  have hle : maximalIdeal B ≤ Ideal.span (s' : Set B) := by
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (maximalIdeal B).fg_of_isNoetherianRing
      (I := maximalIdeal B)
    · rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    · rw [smul_eq_mul, ← pow_two]
      conv_lhs => rw [hmeq]
      exact sup_le_sup_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht2)) _
  have heq : maximalIdeal B = Ideal.span (s' : Set B) := le_antisymm hle hs'le
  have h := Submodule.spanFinrank_span_le_ncard_of_finite (R := B) (s := (s' : Set B))
    (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h
  have h' : (maximalIdeal B).spanFinrank ≤ s'.card := by rw [heq]; exact h
  have h2 := hregB.spanFinrank_maximalIdeal
  rw [← hdim, ← hqd, ← hsc] at h2
  have h3 : (maximalIdeal B).spanFinrank = s.card + 1 := by exact_mod_cast h2
  have := h'.trans hcard
  omega

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularQuotientSpanSingleton
