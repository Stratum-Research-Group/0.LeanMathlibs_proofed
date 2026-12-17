import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.AdjoinedVariablesSubfield
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies (VariableIndex)
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

namespace CubeVariable

abbrev cubeVariable : VariableIndex := Sum.inl 0

theorem cubeVariable_mem_singleton : cubeVariable ∈ ({cubeVariable} : Finset VariableIndex) := Finset.mem_singleton_self _

end CubeVariable

open Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.EmbeddedCubes Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.CubeVariable in
theorem existsCubeInOneVariable_of_cubeFamilyProperties (Fm : CubeFamilyProperties vk) : ExistsCubeInOneVariable vk := by
  intro A N hN
  let S : Finset VariableIndex := {cubeVariable}
  let f : Unit → ↥S := fun _ => ⟨cubeVariable, cubeVariable_mem_singleton⟩
  have hf : Function.Injective f := fun a b _ => Subsingleton.elim a b
  have hgen : IntermediateField.adjoin k (Set.range (baseToAdjoinVarsSubfield A S) ∪ Set.range (adjoinVarsSubfieldVar A S ∘ f)) = ⊤ := by
    have hr : Set.range (adjoinVarsSubfieldVar A S ∘ f) = Set.range (adjoinVarsSubfieldVar A S) := by
      ext y
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨f a, rfl⟩
      · rintro ⟨⟨a, ha⟩, rfl⟩
        have : a = cubeVariable := Finset.mem_singleton.1 ha
        subst this
        exact ⟨(), rfl⟩
    rw [hr]
    exact adjoin_range_union_range_eq_top A S
  obtain ⟨j', F', c', pp, hc⟩ := Fm.cubeEx A (adjoinVarsSubfield A S) (baseToAdjoinVarsSubfield A S) Unit (adjoinVarsSubfieldVar A S ∘ f) (fun _ => N)
    (fun _ => hN) ((algebraicIndependent_adjoinVarsSubfieldVar A S).comp f hf) hgen
  exact ⟨⟨adjoinVarsSubfield A S, j', F', c', pp⟩, baseToAdjoinVarsSubfield A S, adjoinVarsSubfieldVar A S (f ()), hc⟩

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
