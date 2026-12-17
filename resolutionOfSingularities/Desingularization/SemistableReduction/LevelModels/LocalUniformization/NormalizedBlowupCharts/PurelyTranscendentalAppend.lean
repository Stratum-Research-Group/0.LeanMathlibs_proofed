import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.NormalizationAdjoinUnionHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormalizationAdjoin
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem algebraicIndependent_map_append {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {j s : ℕ}
    (K₀ : IntermediateField k K) (χ : Fin j → K) (i : K →ₐ[k] K') (v : Fin s → K')
    (hχ : AlgebraicIndependent K₀ χ) (hv : AlgebraicIndependent i.fieldRange v) :
    AlgebraicIndependent (K₀.map i) (Fin.append (fun a => i (χ a)) v) := by
  have h1 : AlgebraicIndependent (K₀.map i) (i ∘ χ) :=
    hχ.ringHom_of_comp_eq (IntermediateField.equivMap K₀ i) i
      (IntermediateField.equivMap K₀ i).surjective i.injective (by ext z; rfl)
  have hle : K₀.map i ≤ i.fieldRange := by
    rintro _ ⟨z, -, rfl⟩; exact ⟨z, rfl⟩
  let _ : Algebra (K₀.map i) i.fieldRange := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower (K₀.map i) i.fieldRange K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h2 := h1.sumElim_of_tower (S := i.fieldRange) (y := v)
    (by rintro _ ⟨a, rfl⟩; exact ⟨⟨i (χ a), χ a, rfl⟩, rfl⟩) hv
  refine (algebraicIndependent_equiv' (finSumFinEquiv.symm.trans (Equiv.sumComm _ _)) ?_).2 h2
  funext m
  refine Fin.addCases (fun a => ?_) (fun b => ?_) m
  · simp [Fin.append_left]
  · simp [Fin.append_right]

end

section
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem adjoin_range_map_append_eq_top {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {j s : ℕ}
    (K₀ : IntermediateField k K) (χ : Fin j → K) (i : K →ₐ[k] K') (v : Fin s → K')
    (gχ : IntermediateField.adjoin k (Set.range K₀.val ∪ Set.range χ) = ⊤)
    (gv : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) :
    IntermediateField.adjoin k (Set.range (K₀.map i).val ∪
      Set.range (Fin.append (fun a => i (χ a)) v)) = ⊤ := by
  refine eq_top_iff.2 ?_
  rw [← gv, IntermediateField.adjoin_le_iff]
  refine Set.union_subset ?_ ?_
  · rintro _ ⟨z, rfl⟩
    have hz : i z ∈ (IntermediateField.adjoin k (Set.range K₀.val ∪ Set.range χ)).map i := by
      rw [gχ]; exact (IntermediateField.mem_map _).2 ⟨z, trivial, rfl⟩
    rw [IntermediateField.adjoin_map] at hz
    refine (IntermediateField.adjoin_le_iff.2 ?_) hz
    rintro _ ⟨w, hw, rfl⟩
    rcases hw with ⟨z', rfl⟩ | ⟨a, rfl⟩
    · exact IntermediateField.subset_adjoin _ _
        (Or.inl ⟨⟨i z', (IntermediateField.mem_map _).2 ⟨z', z'.2, rfl⟩⟩, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨Fin.castAdd s a, Fin.append_left _ _ _⟩)
  · rintro _ ⟨b, rfl⟩
    exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨Fin.natAdd j b, Fin.append_right _ _ _⟩)

theorem purelyTranscendentalAppend : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PurelyTranscendentalAppend (k := k) := by
  intro K K' _ _ _ _ j s K₀ χ i v hχ hv
  refine ⟨?_, adjoin_range_map_append_eq_top K₀ χ i v hχ.2 hv.2⟩
  have h1 := hχ.1
  rw [IntermediateField.fieldRange_val] at h1
  rw [IntermediateField.fieldRange_val]
  exact algebraicIndependent_map_append K₀ χ i v h1 hv.1

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormalizationAdjoin
