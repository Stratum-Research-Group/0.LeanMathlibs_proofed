import Mathlib

namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.CotangentSpaceRank
open IntermediateField

theorem exists_isTranscendenceBasis_subset {k K ι : Type*} [Field k] [Field K] [Algebra k K] [Finite ι] (a : ι → K)
    (ha : IntermediateField.adjoin k (Set.range a) = ⊤) :
    ∃ s : Set ι, IsTranscendenceBasis k (fun j : s => a j) := by
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range a)) K := by
    rw [← isAlgebraic_adjoin_iff_top, ha, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective topEquiv.surjective
  obtain ⟨t, hts, ht⟩ := _root_.exists_isTranscendenceBasis_subset (R := k) (Set.range a)
  choose g hg using fun x : t => hts x.2
  refine ⟨Set.range g, ?_⟩
  have hinj : Function.Injective (fun j : Set.range g => (⟨a j, by
      obtain ⟨x, hx⟩ := j.2; rw [← hx, hg]; exact x.2⟩ : t)) := by
    rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ h
    have : a (g x) = a (g y) := congrArg Subtype.val h
    rw [hg, hg] at this
    rw [Subtype.ext this]
  have hsurj : Function.Surjective (fun j : Set.range g => (⟨a j, by
      obtain ⟨x, hx⟩ := j.2; rw [← hx, hg]; exact x.2⟩ : t)) := by
    intro x
    exact ⟨⟨g x, x, rfl⟩, Subtype.ext (hg x)⟩
  exact ht.comp_equiv (Equiv.ofBijective _ ⟨hinj, hsurj⟩)

theorem exists_separating_isTranscendenceBasis_subset {k K ι : Type*} [Field k] [Field K] [Algebra k K] [PerfectField k]
    [Finite ι]
    (a : ι → K) (ha : IntermediateField.adjoin k (Set.range a) = ⊤) :
    ∃ s : Set ι, IsTranscendenceBasis k (fun j : s => a j) ∧
      Algebra.IsSeparable (IntermediateField.adjoin k (a '' s)) K := by
  obtain _ | ⟨p, hp, hpk⟩ := CharP.exists' k
  · obtain ⟨s, hs⟩ := exists_isTranscendenceBasis_subset a ha
    refine ⟨s, hs, ?_⟩
    have : Algebra.IsAlgebraic (IntermediateField.adjoin k (a '' s)) K := by
      convert! hs.isAlgebraic_field
      all_goals (ext; simp)
    infer_instance
  have : ExpChar k p := .prime hp.out
  have : CharP K p := .of_ringHom_of_ne_zero (algebraMap k K) p hp.out.ne_zero
  have H : ∀ s : Finset K, LinearIndepOn k _root_.id (s : Set K) →
      LinearIndepOn k (· ^ p) (s : Set K) :=
    fun s hs ↦ by
      apply hs.map_of_injective_injective (frobeniusEquiv k p).symm (frobenius K p).toAddMonoidHom
      · simp
      · intro m hm
        exact (pow_eq_zero_iff hp.out.ne_zero).mp hm
      · intro r m
        change ((frobeniusEquiv k p).symm r • m) ^ p = r • m ^ p
        have h1 := frobenius_apply_frobeniusEquiv_symm k p r
        rw [frobenius_def] at h1
        rw [Algebra.smul_def, Algebra.smul_def, mul_pow, ← map_pow, h1]
  let f : Set ι → IntermediateField k K := fun s =>
    (separableClosure (IntermediateField.adjoin k (a '' s)) K).restrictScalars k
  obtain ⟨s0, hs0⟩ := exists_isTranscendenceBasis_subset a ha
  obtain ⟨s, hs, Hs⟩ := Set.Finite.exists_maximalFor f
    {s : Set ι | IsTranscendenceBasis k (fun j : s => a j)} (Set.toFinite _) ⟨s0, hs0⟩
  refine ⟨s, hs, ?_⟩
  rw [← separableClosure.eq_top_iff, ← (restrictScalars_injective k).eq_iff,
    restrictScalars_top, eq_top_iff, ← ha, adjoin_le_iff]
  rintro _ ⟨x, rfl⟩
  by_contra hn
  have hns : x ∉ s := fun h =>
    hn (le_restrictScalars_separableClosure _ (subset_adjoin _ _ ⟨x, h, rfl⟩))
  obtain ⟨i, hi₁, hi₂⟩ := exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow'
    p hp.out (a := a) H s x hs hns
  refine not_lt_iff_le_imp_ge.mpr (Hs hi₁) (SetLike.lt_iff_le_and_exists.mpr ⟨?_, a x, ?_, hn⟩)
  · rw [separableClosure_le_separableClosure_iff, adjoin_le_iff]
    rintro _ ⟨j, hj, rfl⟩
    obtain rfl | ne := eq_or_ne j i
    · exact hi₂
    · exact le_restrictScalars_separableClosure _ (subset_adjoin _ _ ⟨j, ⟨Or.inr hj, ne⟩, rfl⟩)
  · obtain rfl | ne := eq_or_ne x i
    · exact hi₂
    · exact le_restrictScalars_separableClosure _ (subset_adjoin _ _ ⟨x, ⟨Or.inl rfl, ne⟩, rfl⟩)

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.CotangentSpaceRank
