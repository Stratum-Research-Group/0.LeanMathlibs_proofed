import Desingularization.FunctorialResolution.SmoothLocus.FrobeniusImage
universe u

namespace Desingularization.FunctorialResolution.SmoothLocus

theorem exists_separatingTranscendenceBasis_subset {k K : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] (G : Set K) (hG : IntermediateField.adjoin k G = ⊤) :
    ∃ s : Finset K, (s : Set K) ⊆ G ∧ IsTranscendenceBasis k (Subtype.val : s → K) ∧
      Algebra.IsSeparable (IntermediateField.adjoin k (s : Set K)) K := by
  classical
  obtain ⟨s₀, hs₀⟩ := IntermediateField.fg_top k K
  have : Algebra.IsAlgebraic (Algebra.adjoin k (s₀ : Set K)) K := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, hs₀, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨t₀, ht₀s, ht₀⟩ := exists_isTranscendenceBasis_subset (R := k) (s₀ : Set K)
  have hfin : ∀ t : Set K, IsTranscendenceBasis k ((↑) : t → K) → t.Finite := by
    intro t ht
    rw [← Set.finite_coe_iff, ← Cardinal.mk_lt_aleph0_iff, ht.cardinalMk_eq ht₀,
      Cardinal.mk_lt_aleph0_iff, Set.finite_coe_iff]
    exact s₀.finite_toSet.subset ht₀s
  have : Algebra.IsAlgebraic (Algebra.adjoin k G) K := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, hG, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨t, htG, ht⟩ := exists_isTranscendenceBasis_subset (R := k) G
  lift t to Finset K using hfin t ht
  obtain _ | ⟨p, hp, hpk⟩ := CharP.exists' k
  ·
    have : Algebra.IsAlgebraic (IntermediateField.adjoin k (t : Set K)) K := by
      convert ht.isAlgebraic_field <;> simp
    exact ⟨t, htG, ht, inferInstance⟩
  have : ExpChar k p := .prime hp.out
  have : CharP K p := .of_ringHom_of_ne_zero (algebraMap k K) p hp.out.ne_zero
  have H : ∀ s : Finset K,
      LinearIndepOn k _root_.id (s : Set K) → LinearIndepOn k (· ^ p) (s : Set K) := by
    intro s hs
    set_option backward.isDefEq.respectTransparency.types false in
    apply hs.map_of_injective_injective (frobeniusEquiv k p).symm (frobenius K p).toAddMonoidHom <;>
      simp [frobenius, Algebra.smul_def, mul_pow, ← map_pow, frobeniusEquiv_symm_pow]
  let d (s : Finset K) := Field.finInsepDegree (IntermediateField.adjoin k (s : Set K)) K
  let S : Set (Finset K) := {s | (s : Set K) ⊆ G ∧ IsTranscendenceBasis k ((↑) : s → K)}
  have hS : S.Nonempty := ⟨t, htG, ht⟩
  set s := d.argminOn S hS with hs_def
  have hsS : s ∈ S := d.argminOn_mem S hS
  let L : Finset K → IntermediateField k K := fun u ↦
    (separableClosure (IntermediateField.adjoin k (u : Set K)) K).restrictScalars k
  have hmax : ∀ u ∈ S, ¬ L s < L u := by
    intro u hu hlt
    have : Module.Finite (IntermediateField.adjoin k (s : Set K)) K := by
      apply +allowSynthFailures Algebra.finite_of_essFiniteType_of_isAlgebraic
      · exact .of_comp k _ _
      · have h := hsS.2.isAlgebraic_field
        have e₂ : IntermediateField.adjoin k (Set.range (Subtype.val : s → K)) =
            IntermediateField.adjoin k (s : Set K) := by
          congr 1; ext; simp
        rw [e₂] at h
        exact h
    have : Module.Finite ((separableClosure (IntermediateField.adjoin k (s : Set K)) K).restrictScalars k) K :=
      inferInstanceAs <| Module.Finite (separableClosure (IntermediateField.adjoin k (s : Set K)) K) K
    exact d.not_lt_argminOn S hu (by apply IntermediateField.finrank_lt_of_gt hlt)
  have key : G ⊆ (L s : Set K) := by
    intro n hnG
    by_contra hn
    have hns : n ∉ (s : Set K) := fun h ↦ hn (le_restrictScalars_separableClosure _
      (IntermediateField.subset_adjoin _ _ h))
    obtain ⟨i, hi₁, hi₂⟩ := exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow'
      p hp.out (a := _root_.id) H (s : Set K) n hsS.2 hns
    rw [Set.image_id] at hi₂
    have e : (((insert n s).erase i : Finset K) : Set K) = insert n (s : Set K) \ {i} := by
      ext x; simp [and_comm]
    have hu : ((insert n s).erase i) ∈ S := by
      refine ⟨?_, ?_⟩
      · rw [e]
        rintro x ⟨hx | hx, -⟩
        · exact hx ▸ hnG
        · exact hsS.1 hx
      · have h₁ := hi₁
        rw [← e] at h₁
        exact h₁
    refine hmax _ hu (SetLike.lt_iff_le_and_exists.mpr ⟨?_, n, ?_, hn⟩)
    · show (separableClosure _ K).restrictScalars k ≤ (separableClosure _ K).restrictScalars k
      rw [separableClosure_le_separableClosure_iff, IntermediateField.adjoin_le_iff, e]
      intro x hx
      obtain rfl | ne := eq_or_ne x i
      · exact hi₂
      · exact le_restrictScalars_separableClosure _
          (IntermediateField.subset_adjoin _ _ ⟨.inr hx, ne⟩)
    · show n ∈ (separableClosure _ K).restrictScalars k
      rw [e]
      obtain rfl | ne := eq_or_ne n i
      · exact hi₂
      · exact le_restrictScalars_separableClosure _
          (IntermediateField.subset_adjoin _ _ ⟨.inl rfl, ne⟩)
  refine ⟨s, hsS.1, hsS.2, ?_⟩
  rw [← separableClosure.eq_top_iff, ← (IntermediateField.restrictScalars_injective k).eq_iff,
    IntermediateField.restrictScalars_top, eq_top_iff, ← hG, IntermediateField.adjoin_le_iff]
  exact key

end Desingularization.FunctorialResolution.SmoothLocus
