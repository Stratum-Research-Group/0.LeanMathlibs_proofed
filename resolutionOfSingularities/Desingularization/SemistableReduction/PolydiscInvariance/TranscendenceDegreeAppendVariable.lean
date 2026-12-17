import Desingularization.SemistableReduction.PolydiscInvariance.TranscendentalSnoc
open scoped BigOperators
open IntermediateField
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations.VarsFactorThroughRatFunc
universe u
variable (k : Type u) [Field k]

theorem varsSnocTrdeg : VarsSnocTrdeg k := by
  intro K K' _ _ _ _ i u j K₀ χ hu hχ
  refine ⟨⟨?_, ?_⟩, (IntermediateField.equivMap K₀ i).trdeg_eq.symm⟩
  · rw [IntermediateField.fieldRange_val]
    have hχ1 : AlgebraicIndependent K₀ χ := by
      have := hχ.1
      rwa [IntermediateField.fieldRange_val] at this
    refine algebraicIndependent_snoc_of_transcendental _ u (algebraicIndependent_map_intermediateField i K₀ χ hχ1) ?_
    have hu' : Transcendental i.fieldRange u := by simpa using hu.1.transcendental 0
    refine transcendental_adjoin_of_le_fieldRange i u hu' _ ?_ _ ?_
    · intro y hy
      obtain ⟨x, _, rfl⟩ := (IntermediateField.mem_map _).1 hy
      exact AlgHom.mem_fieldRange.2 ⟨x, rfl⟩
    · rintro _ ⟨a, rfl⟩
      exact AlgHom.mem_fieldRange.2 ⟨χ a, rfl⟩
  · rw [eq_top_iff, ← hu.2, IntermediateField.adjoin_le_iff]
    rintro y (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · have hf : f ∈ adjoin k (Set.range K₀.val ∪ Set.range χ) :=
        hχ.2 ▸ IntermediateField.mem_top
      have h1 : i f ∈ (adjoin k (Set.range K₀.val ∪ Set.range χ)).map i :=
        (IntermediateField.mem_map _).2 ⟨f, hf, rfl⟩
      rw [adjoin_map] at h1
      refine (adjoin_le_iff.2 ?_) h1
      rintro _ ⟨z, (⟨y, rfl⟩ | ⟨a, rfl⟩), rfl⟩
      · exact subset_adjoin _ _
          (Or.inl ⟨⟨i y, (IntermediateField.mem_map _).2 ⟨y, y.2, rfl⟩⟩, rfl⟩)
      · exact subset_adjoin _ _ (Or.inr ⟨a.castSucc, by simp⟩)
    · rw [Fin.fin_one_eq_zero a]
      exact subset_adjoin _ _ (Or.inr ⟨Fin.last j, by simp⟩)

end Desingularization.SemistableReduction.CubeTranslations
