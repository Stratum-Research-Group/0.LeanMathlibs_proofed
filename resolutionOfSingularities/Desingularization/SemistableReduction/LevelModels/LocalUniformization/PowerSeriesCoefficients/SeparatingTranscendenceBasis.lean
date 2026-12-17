import Mathlib
universe u_1 u_2

theorem Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsHomogeneousLogCoord.exists_subset_isTranscendenceBasis_isSeparable {k : Type u_1} {E : Type u_2} [Field k] [Field E] [Algebra k E]
    [PerfectField k] (T : Finset E) (hT : IntermediateField.adjoin k (T : Set E) = ⊤) :
    ∃ s : Finset E, s ≤ T ∧ IsTranscendenceBasis k (Subtype.val : s → E) ∧
      Algebra.IsSeparable (IntermediateField.adjoin k (s : Set E)) E := by
  classical
  have selfsep : ∀ (s : Finset E) (y : E), y ∈ s →
      IsSeparable (IntermediateField.adjoin k (s : Set E)) y := fun s y hy =>
    isSeparable_algebraMap
      (⟨y, IntermediateField.subset_adjoin k _ hy⟩ : IntermediateField.adjoin k (s : Set E))
  have mono : ∀ (s s' : Finset E),
      (∀ y ∈ s, IsSeparable (IntermediateField.adjoin k (s' : Set E)) y) →
      ∀ x : E, IsSeparable (IntermediateField.adjoin k (s : Set E)) x →
        IsSeparable (IntermediateField.adjoin k (s' : Set E)) x := by
    intro s s' hs x hx
    have hle := (separableClosure_le_separableClosure_iff k E
      (IntermediateField.adjoin k (s' : Set E)) (L := IntermediateField.adjoin k (s : Set E))).mpr (by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        exact (IntermediateField.mem_restrictScalars k).mpr (mem_separableClosure_iff.mpr (hs y hy)))
    have hx' := hle ((IntermediateField.mem_restrictScalars k).mpr (mem_separableClosure_iff.mpr hx))
    exact mem_separableClosure_iff.mp ((IntermediateField.mem_restrictScalars k).mp hx')
  have : Algebra.IsAlgebraic (Algebra.adjoin k (T : Set E)) E := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, hT]
    exact ⟨fun x => isAlgebraic_algebraMap (⟨x, IntermediateField.mem_top⟩ : (⊤ : IntermediateField k E))⟩
  obtain ⟨u, huT, hu⟩ := exists_isTranscendenceBasis_subset (R := k) (T : Set E)
  obtain ⟨u', rfl⟩ := ((T.finite_toSet).subset huT).exists_finset_coe
  set C := T.powerset.filter (fun s : Finset E => IsTranscendenceBasis k (Subtype.val : ↥s → E)) with hC
  have hC0 : u' ∈ C := by
    rw [hC, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.coe_subset.mp huT, hu⟩
  obtain ⟨s, hsC, hsmax⟩ := Finset.exists_max_image C
    (fun s => (T.filter (fun t => IsSeparable (IntermediateField.adjoin k (s : Set E)) t)).card)
    ⟨u', hC0⟩
  rw [hC, Finset.mem_filter, Finset.mem_powerset] at hsC
  obtain ⟨hsT, hsTB⟩ := hsC
  have hall : ∀ t ∈ T, IsSeparable (IntermediateField.adjoin k (s : Set E)) t := by
    intro n hnT
    by_contra hn
    obtain ⟨p, hp⟩ := ExpChar.exists k
    rcases expChar_is_prime_or_one k p with hprime | rfl
    · have : ExpChar E p := expChar_of_injective_algebraMap (algebraMap k E).injective p
      have := PerfectField.toPerfectRing (K := k) p
      have hpow : ∀ s0 : Finset E, LinearIndepOn k id (s0 : Set E) →
          LinearIndepOn k (fun x : E => x ^ p) (s0 : Set E) := by
        intro s0 hs0
        rw [LinearIndepOn, linearIndependent_iff'] at hs0 ⊢
        intro t g hg i hi
        have h1 : (∑ j ∈ t, (frobeniusEquiv k p).symm (g j) • id (j : E)) ^ p = 0 := by
          rw [← frobenius_def, map_sum, ← hg]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [frobenius_def, smul_pow, ← frobenius_def (R := k) (p := p), frobenius_apply_frobeniusEquiv_symm]
          rfl
        have key := hs0 t (fun j => (frobeniusEquiv k p).symm (g j)) (pow_eq_zero_iff hprime.ne_zero |>.mp h1) i hi
        exact (map_eq_zero_iff _ (frobeniusEquiv k p).symm.injective).mp key
      have hns : n ∉ (s : Set E) := fun h => hn (selfsep s n h)
      obtain ⟨i, hiTB, hisep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow'
        (a := id) p hprime hpow (s : Set E) n hsTB hns
      have hcoe : (((insert n s) \ {i} : Finset E) : Set E) = insert n (s : Set E) \ {i} := by simp
      have hs'TB : IsTranscendenceBasis k (Subtype.val : ((insert n s) \ {i} : Finset E) → E) := by
        change IsTranscendenceBasis k (Subtype.val : ((((insert n s) \ {i} : Finset E)) : Set E) → E)
        rw [hcoe]
        exact hiTB
      have hisep' : IsSeparable (IntermediateField.adjoin k ((((insert n s) \ {i} : Finset E)) : Set E)) i := by
        rw [hcoe]
        rw [Set.image_id] at hisep
        exact hisep
      by_cases hin : i = n
      · subst hin
        apply hn
        have hss : ((insert i s) \ {i} : Finset E) = s := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨h | h, h'⟩
            · exact absurd h h'
            · exact h
          · intro h
            exact ⟨Or.inr h, fun e => hns (e ▸ h)⟩
        rw [hss] at hisep'
        exact hisep'
      · have hs'T : ((insert n s) \ {i} : Finset E) ⊆ T := by
          intro x hx
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx.1 with rfl | h
          · exact hnT
          · exact hsT h
        have hsub : ∀ y ∈ s, IsSeparable (IntermediateField.adjoin k
            ((((insert n s) \ {i} : Finset E)) : Set E)) y := by
          intro y hy
          by_cases hyi : y = i
          · subst hyi
            exact hisep'
          · exact selfsep _ y (by simp [hy, hyi])
        have hlt : (T.filter (fun t => IsSeparable (IntermediateField.adjoin k (s : Set E)) t)).card <
            (T.filter (fun t => IsSeparable (IntermediateField.adjoin k
              ((((insert n s) \ {i} : Finset E)) : Set E)) t)).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨n, Finset.mem_filter.mpr ⟨hnT, selfsep _ n (by simp [Ne.symm hin])⟩,
              fun h => hn (Finset.mem_filter.mp h).2⟩
          · intro t ht
            rw [Finset.mem_filter] at ht ⊢
            exact ⟨ht.1, mono s _ hsub t ht.2⟩
        have hle := hsmax ((insert n s) \ {i})
          (by rw [hC, Finset.mem_filter, Finset.mem_powerset]; exact ⟨hs'T, hs'TB⟩)
        exact absurd hle (not_le.mpr hlt)
    · have := charZero_of_expChar_one' k
      have : Algebra.IsAlgebraic (IntermediateField.adjoin k (s : Set E)) E := by
        have h := hsTB.isAlgebraic_field
        rw [Subtype.range_coe_subtype] at h
        exact h
      exact hn (Algebra.IsSeparable.isSeparable _ n)
  refine ⟨s, hsT, hsTB, ⟨fun x => ?_⟩⟩
  have hx : x ∈ IntermediateField.adjoin k (T : Set E) := by
    rw [hT]
    exact IntermediateField.mem_top
  have hle : IntermediateField.adjoin k (T : Set E) ≤ IntermediateField.restrictScalars k
      (separableClosure (IntermediateField.adjoin k (s : Set E)) E) := by
    rw [IntermediateField.adjoin_le_iff]
    intro t ht
    exact (IntermediateField.mem_restrictScalars k).mpr (mem_separableClosure_iff.mpr (hall t ht))
  exact mem_separableClosure_iff.mp ((IntermediateField.mem_restrictScalars k).mp (hle hx))
