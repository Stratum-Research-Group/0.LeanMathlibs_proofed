import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MaximalIdealDecomposition
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RegularLocusOpen
universe u

open IsLocalRing

theorem isRegularLocalRing_quotient_spanImage_of_maximalIdeal_eq {L : Type u} [CommRing L] [IsLocalRing L] [IsNoetherianRing L] {r c : ℕ} (z : Fin r → L)
    (w : Fin c → L) (hm : maximalIdeal L = Ideal.span (Set.range z ∪ Set.range w))
    (hd : ringKrullDim L = ((r + c : ℕ) : WithBot ℕ∞)) (T : Finset (Fin r)) :
    IsRegularLocalRing (L ⧸ spanImage z T) ∧ ∀ j ∉ T, Ideal.Quotient.mk (spanImage z T) (z j) ≠ 0 := by
  classical
  have hz : ∀ i, z i ∈ maximalIdeal L := fun i => hm ▸ Ideal.subset_span (Or.inl ⟨i, rfl⟩)
  have hw : ∀ j, w j ∈ maximalIdeal L := fun j => hm ▸ Ideal.subset_span (Or.inr ⟨j, rfl⟩)
  have hzle : spanImage z T ≤ maximalIdeal L := spanImage_le z T _ (fun i _ => hz i)
  haveI := isLocalRing_quotient_of_le_maximalIdeal (spanImage z T) hzle
  have hTr : T.card ≤ r := by simpa using Finset.card_le_univ T
  constructor
  · set s : Finset L := Tᶜ.image z ∪ Finset.univ.image w with hs
    have hsc : s.card ≤ (r - T.card) + c := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
      · refine Finset.card_image_le.trans ?_
        rw [Finset.card_compl, Fintype.card_fin]
      · exact Finset.card_image_le.trans (by simp)
    have hmQ : maximalIdeal (L ⧸ spanImage z T) = Ideal.span ((s.image (Ideal.Quotient.mk (spanImage z T)) : Finset _) : Set _) := by
      apply le_antisymm
      · rw [Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularQuotientCotangent.maximalIdeal_quotient_eq_map, hm, Ideal.map_span, Ideal.span_le]
        rintro _ ⟨a, ha, rfl⟩
        rcases ha with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · by_cases hi : i ∈ T
          · rw [Ideal.Quotient.eq_zero_iff_mem.2 (mem_spanImage z hi)]; exact zero_mem _
          · exact Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _
              (Finset.mem_union_left _ (Finset.mem_image_of_mem z (Finset.mem_compl.2 hi)))))
        · exact Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _
            (Finset.mem_union_right _ (Finset.mem_image_of_mem w (Finset.mem_univ _)))))
      · rw [Ideal.span_le]
        intro q hq
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hq
        obtain ⟨a, ha, rfl⟩ := hq
        rw [Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularQuotientCotangent.maximalIdeal_quotient_eq_map]
        apply Ideal.mem_map_of_mem
        rcases Finset.mem_union.1 ha with ha | ha
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha; exact hz i
        · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha; exact hw j
    have hμ : (maximalIdeal (L ⧸ spanImage z T)).spanFinrank ≤ (r - T.card) + c := by
      rw [hmQ]
      exact (Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.spanFinrank_span_finset_le _).trans (Finset.card_image_le.trans hsc)
    obtain ⟨n, hn, -⟩ := exists_ringKrullDim_eq_le_spanFinrank (L ⧸ spanImage z T)
    have hlow := ringKrullDim_le_ringKrullDim_quotient_add_encard (z '' (T : Set (Fin r)))
      (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal]; rintro _ ⟨i, -, rfl⟩; exact hz i)
    rw [← spanImage_eq, hn, hd] at hlow
    have henc : (z '' (T : Set (Fin r))).encard ≤ T.card := by
      refine (Set.encard_image_le _ _).trans ?_
      rw [Set.encard_coe_eq_coe_finsetCard]
    have h3 : ((r + c : ℕ) : WithBot ℕ∞) ≤ ((n + T.card : ℕ) : WithBot ℕ∞) := by
      refine hlow.trans ?_
      push_cast
      gcongr
      exact_mod_cast henc
    have h4 : r + c ≤ n + T.card := by exact_mod_cast h3
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    rw [hn]
    exact_mod_cast (hμ.trans (by omega))
  · intro j hj h0
    have hj' : z j ∈ spanImage z T := Ideal.Quotient.eq_zero_iff_mem.1 h0
    set s : Finset L := (Finset.univ.erase j).image z ∪ Finset.univ.image w with hs
    have hsc : s.card ≤ (r - 1) + c := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
      · refine Finset.card_image_le.trans ?_
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      · exact Finset.card_image_le.trans (by simp)
    have hTs : spanImage z T ≤ Ideal.span (s : Set L) := by
      refine spanImage_le z T _ (fun i hi => Ideal.subset_span ?_)
      have : i ≠ j := fun e => hj (e ▸ hi)
      exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem z (Finset.mem_erase.2 ⟨this, Finset.mem_univ _⟩)))
    have hmeq : maximalIdeal L = Ideal.span (s : Set L) := by
      apply le_antisymm
      · rw [hm, Ideal.span_le]
        rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · by_cases hij : i = j
          · subst hij; exact hTs hj'
          · exact Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_union_left _
              (Finset.mem_image_of_mem z (Finset.mem_erase.2 ⟨hij, Finset.mem_univ _⟩))))
        · exact Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem w (Finset.mem_univ _))))
      · rw [Ideal.span_le]
        intro a ha
        rcases Finset.mem_union.1 ha with ha | ha
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha; exact hz i
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha; exact hw i
    have h1 := ringKrullDim_le_spanFinrank_maximalIdeal L
    rw [hd, hmeq] at h1
    have h2 := (Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.spanFinrank_span_finset_le s).trans hsc
    have h3 : r + c ≤ (Ideal.span (s : Set L)).spanFinrank := by exact_mod_cast h1
    have : 0 < r := Fin.pos j
    omega

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RegularLocusOpen
