import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.AdjoinedVariablesSubfield
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
namespace EmbeddedCubes
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies (VariableIndex)
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

noncomputable section

structure EmbeddedCube (A : LocalizedFrame vk) (S : Finset VariableIndex) where
  B : LocalizedFrame vk
  e : B.K →ₐ[k] AmbientField A
  j : A.K →ₐ[k] B.K
  v : ↥S → B.K
  rng : ∀ x, e x ∈ adjoinVarsSubfield A S
  srj : ∀ y ∈ adjoinVarsSubfield A S, ∃ x, e x = y
  ej : ∀ x, e (j x) = algebraMap A.K (AmbientField A) x
  ev : ∀ a, e (v a) = ambientVar A a.1
  cube : IsCube A B j v (fun a => variableBoundExponent a.1)

theorem exists_algebraMap_eq_of_mem_adjoinVarsSubfield_empty (A : LocalizedFrame vk) {y : AmbientField A} (hy : y ∈ adjoinVarsSubfield A ∅) : ∃ x : A.K, algebraMap A.K (AmbientField A) x = y := by
  have hle : adjoinVarsSubfield A ∅ ≤ (IsScalarTower.toAlgHom k A.K (AmbientField A)).fieldRange := by
    unfold adjoinVarsSubfield
    rw [IntermediateField.adjoin_le_iff]
    rintro z (⟨x, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨x, rfl⟩
    · simp at ha
  exact hle hy

theorem exists_embeddedCube [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (Fm : CubeFamilyProperties vk) (h1 : IsCubeRefl vk) (A : LocalizedFrame vk) (S : Finset VariableIndex) :
    ∃ P : EmbeddedCube A S, S = ∅ → P.B = A := by
  by_cases hS : S = ∅
  · subst hS
    have : IsEmpty ↥(∅ : Finset VariableIndex) := ⟨fun a => Finset.notMem_empty _ a.2⟩
    refine ⟨⟨A, IsScalarTower.toAlgHom k A.K (AmbientField A), AlgHom.id k A.K, fun a => isEmptyElim a,
      fun x => algebraMap_mem_adjoinVarsSubfield A ∅ x, fun y hy => exists_algebraMap_eq_of_mem_adjoinVarsSubfield_empty A hy, fun x => rfl, fun a => isEmptyElim a,
      h1 A _ _ _⟩, fun _ => rfl⟩
  · obtain ⟨j', F', c', pp, hc⟩ := Fm.cubeEx A (adjoinVarsSubfield A S) (baseToAdjoinVarsSubfield A S) (↥S) (adjoinVarsSubfieldVar A S) (fun a => variableBoundExponent a.1)
      (fun a => by rcases a with ⟨(_ | ⟨_, _⟩), _⟩ <;> simp [variableBoundExponent]) (algebraicIndependent_adjoinVarsSubfieldVar A S) (adjoin_range_union_range_eq_top A S)
    exact ⟨⟨⟨adjoinVarsSubfield A S, j', F', c', pp⟩, (adjoinVarsSubfield A S).val, baseToAdjoinVarsSubfield A S, adjoinVarsSubfieldVar A S, fun x => x.2,
      fun y hy => ⟨⟨y, hy⟩, rfl⟩, fun x => rfl, fun a => rfl, hc⟩, fun h => (hS h).elim⟩

variable [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (Fm : CubeFamilyProperties vk) (h1 : IsCubeRefl vk) (A : LocalizedFrame vk)

def chosenEmbeddedCube (S : Finset VariableIndex) : EmbeddedCube A S := Classical.choose (exists_embeddedCube Fm h1 A S)

theorem chosenEmbeddedCube_frame_empty : (chosenEmbeddedCube Fm h1 A ∅).B = A := Classical.choose_spec (exists_embeddedCube Fm h1 A ∅) rfl

theorem chosenEmbeddedCube_embedding_injective (S : Finset VariableIndex) : Function.Injective (chosenEmbeddedCube Fm h1 A S).e :=
  (chosenEmbeddedCube Fm h1 A S).e.toRingHom.injective

def liftOfSubset {S T : Finset VariableIndex} (h : S ⊆ T) : (chosenEmbeddedCube Fm h1 A S).B.K →ₐ[k] (chosenEmbeddedCube Fm h1 A T).B.K :=
  (AlgEquiv.ofInjectiveField (chosenEmbeddedCube Fm h1 A T).e).symm.toAlgHom.comp
    ((chosenEmbeddedCube Fm h1 A S).e.codRestrict (chosenEmbeddedCube Fm h1 A T).e.range (fun x => by
      obtain ⟨y, hy⟩ := (chosenEmbeddedCube Fm h1 A T).srj _ (adjoinVarsSubfield_mono A h ((chosenEmbeddedCube Fm h1 A S).rng x))
      exact ⟨y, hy⟩))

theorem chosenEmbeddedCube_embedding_liftOfSubset {S T : Finset VariableIndex} (h : S ⊆ T) (x : (chosenEmbeddedCube Fm h1 A S).B.K) :
    (chosenEmbeddedCube Fm h1 A T).e (liftOfSubset Fm h1 A h x) = (chosenEmbeddedCube Fm h1 A S).e x := by
  have := congrArg Subtype.val ((AlgEquiv.ofInjectiveField (chosenEmbeddedCube Fm h1 A T).e).apply_symm_apply
    ((chosenEmbeddedCube Fm h1 A S).e.codRestrict (chosenEmbeddedCube Fm h1 A T).e.range (fun x => by
      obtain ⟨y, hy⟩ := (chosenEmbeddedCube Fm h1 A T).srj _ (adjoinVarsSubfield_mono A h ((chosenEmbeddedCube Fm h1 A S).rng x))
      exact ⟨y, hy⟩) x))
  exact this

end
end EmbeddedCubes
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
