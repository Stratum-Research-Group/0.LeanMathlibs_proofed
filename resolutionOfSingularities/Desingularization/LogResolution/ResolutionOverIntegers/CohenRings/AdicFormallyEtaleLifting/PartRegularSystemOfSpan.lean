import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.QuotientByPartRegularSystem

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient

open IsLocalRing

universe u

theorem isPartRegularSystemOfParameters_of_span_eq_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {n : ℕ} (a : Fin n → R) (T : Finset R)
    (hspan : Ideal.span (Set.range a ∪ (T : Set R)) = maximalIdeal R)
    (hcard : n + T.card ≤ (maximalIdeal R).spanFinrank) : IsPartRegularSystemOfParameters a := by
  classical
  have ham : ∀ i, a i ∈ maximalIdeal R := fun i => by
    rw [← hspan]; exact Ideal.subset_span (Or.inl ⟨i, rfl⟩)
  refine ⟨ham, fun c hc i0 => ?_⟩
  by_contra hi0
  have hu : IsUnit (c i0) := by
    by_contra h; exact hi0 ((mem_maximalIdeal _).mpr h)
  obtain ⟨v, hv⟩ := hu
  let S : Finset R := (Finset.univ.erase i0).image a ∪ T
  let N : Ideal R := Ideal.span (S : Set R)
  have hsplit : (∑ i, c i * a i) = c i0 * a i0 + ∑ i ∈ Finset.univ.erase i0, c i * a i :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
  have hN : ∀ i ∈ Finset.univ.erase i0, a i ∈ N := fun i hi =>
    Ideal.subset_span (by simp only [S, Finset.coe_union, Finset.coe_image]; exact Or.inl ⟨i, hi, rfl⟩)
  have hle : maximalIdeal R ≤ N ⊔ maximalIdeal R • maximalIdeal R := by
    conv_lhs => rw [← hspan]
    rw [Ideal.span_le]
    rintro y (⟨i, rfl⟩ | hy)
    · by_cases hi : i = i0
      · subst hi
        have e : a i = (↑v⁻¹ : R) * (∑ j, c j * a j) -
            (↑v⁻¹ : R) * ∑ j ∈ Finset.univ.erase i, c j * a j := by
          rw [hsplit, ← hv, mul_add, add_sub_cancel_right, ← mul_assoc, Units.inv_mul, one_mul]
        rw [e, Ideal.smul_eq_mul, ← pow_two]
        refine Ideal.sub_mem _ (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ hc))
          (Ideal.mem_sup_left (Ideal.mul_mem_left _ _
            (Ideal.sum_mem _ fun j hj => Ideal.mul_mem_left _ _ (hN j hj))))
      · exact Ideal.mem_sup_left (hN i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩))
    · exact Ideal.mem_sup_left (Ideal.subset_span (by
        simp only [S, Finset.coe_union]; exact Or.inr hy))
  have hmN : maximalIdeal R ≤ N :=
    Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (maximalIdeal_le_jacobson ⊥) hle
  have hNm : N ≤ maximalIdeal R := by
    rw [Ideal.span_le]
    intro y hy
    simp only [S, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image] at hy
    rcases hy with ⟨i, _, rfl⟩ | hy
    · exact ham i
    · rw [← hspan]; exact Ideal.subset_span (Or.inr hy)
  have h1 : (maximalIdeal R).spanFinrank ≤ S.card := by
    rw [le_antisymm hmN hNm]
    exact Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.spanFinrank_span_finset_le S
  have h2 : S.card ≤ (n - 1) + T.card := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have h3 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact i0.elim0)
  omega

theorem isPartRegularSystemOfParameters_of_append_left {R : Type*} [CommRing R] [IsLocalRing R] {n k : ℕ} (a : Fin n → R)
    (b : Fin k → R) (h : IsPartRegularSystemOfParameters (Fin.append a b)) : IsPartRegularSystemOfParameters a := by
  refine ⟨fun i => by simpa using h.1 (Fin.castAdd k i), fun c hc i => ?_⟩
  have := h.2 (Fin.append c 0) (by
    rw [Fin.sum_univ_add]
    simpa using hc) (Fin.castAdd k i)
  simpa using this

theorem partRegularSystemOfRegularQuotient : PartRegularSystemOfRegularQuotient.{u} := by
  intro R _ _ n a ham hQ hdim
  classical
  have := hQ
  set I := spanRange a with hIdef
  obtain ⟨s, hs, hspan⟩ := (IsNoetherian.noetherian (maximalIdeal (R ⧸ I))).exists_span_set_encard_eq_spanFinrank
  have hfin : s.Finite := Set.finite_of_encard_eq_coe hs
  let σ : R ⧸ I → R := Function.surjInv Ideal.Quotient.mk_surjective
  have hσ : ∀ q, Ideal.Quotient.mk I (σ q) = q := Function.surjInv_eq Ideal.Quotient.mk_surjective
  let T : Finset R := hfin.toFinset.image σ
  have hsm : ∀ q ∈ s, q ∈ maximalIdeal (R ⧸ I) := fun q hq => hspan ▸ Submodule.subset_span hq
  have hJm : Ideal.span (Set.range a ∪ (T : Set R)) ≤ maximalIdeal R := by
    rw [Ideal.span_le]
    rintro y (⟨i, rfl⟩ | hy)
    · exact ham i
    · simp only [T, Finset.coe_image, Set.Finite.coe_toFinset, Set.mem_image] at hy
      obtain ⟨q, hq, rfl⟩ := hy
      exact (mk_mem_maximalIdeal_iff _).mp ((hσ q).symm ▸ hsm q hq)
  have hmJ : maximalIdeal R ≤ Ideal.span (Set.range a ∪ (T : Set R)) := by
    intro y hy
    have hLeSpan : I ≤ Ideal.span (Set.range a ∪ (T : Set R)) :=
      Ideal.span_mono Set.subset_union_left
    have hsJ : maximalIdeal (R ⧸ I) ≤
        (Ideal.span (Set.range a ∪ (T : Set R))).map (Ideal.Quotient.mk I) := by
      rw [← hspan, Submodule.span_le]
      intro q hq
      rw [← hσ q]
      refine Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inr ?_))
      simp only [T, Finset.coe_image, Set.Finite.coe_toFinset]
      exact ⟨q, hq, rfl⟩
    have := hsJ ((mk_mem_maximalIdeal_iff y).mpr hy)
    rw [Ideal.mem_quotient_iff_mem_sup, sup_eq_left.mpr hLeSpan] at this
    exact this
  refine isPartRegularSystemOfParameters_of_span_eq_maximalIdeal a T (le_antisymm hJm hmJ) ?_
  have hT : T.card ≤ (maximalIdeal (R ⧸ I)).spanFinrank := by
    refine Finset.card_image_le.trans ?_
    have h := hs
    rw [← Set.Finite.coe_toFinset hfin, Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h.le
  have hR := (inferInstance : IsRegularLocalRing R).spanFinrank_maximalIdeal
  have hQ' := hQ.spanFinrank_maximalIdeal
  rw [← hQ', ← hR] at hdim
  have : (maximalIdeal (R ⧸ I)).spanFinrank + n = (maximalIdeal R).spanFinrank := by
    exact_mod_cast hdim
  omega

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient
