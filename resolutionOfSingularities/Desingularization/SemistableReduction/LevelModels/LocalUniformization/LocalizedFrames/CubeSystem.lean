import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.EmbeddedCube
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies (VariableIndex)
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

namespace EmbeddedCubes
noncomputable section

def sumSdiffEquiv {S T : Finset VariableIndex} (h : S ⊆ T) : ↥S ⊕ ↥(T \ S) ≃ ↥T where
  toFun := fun x => match x with
    | Sum.inl a => ⟨a.1, h a.2⟩
    | Sum.inr a => ⟨a.1, (Finset.mem_sdiff.1 a.2).1⟩
  invFun := fun x => by
    classical
    exact if hx : x.1 ∈ S then Sum.inl ⟨x.1, hx⟩ else Sum.inr ⟨x.1, Finset.mem_sdiff.2 ⟨x.2, hx⟩⟩
  left_inv := by
    classical
    rintro (a | a)
    · simp [a.2]
    · simp [(Finset.mem_sdiff.1 a.2).2]
  right_inv := by
    classical
    intro x
    by_cases hx : x.1 ∈ S <;> simp [hx]

variable (Fm : CubeFamilyProperties vk) (h1 : IsCubeRefl vk) (h2 : IsCubeOfComp vk) (A : LocalizedFrame vk)

def cubeSystem : CubeSystem vk where
  A S := (chosenEmbeddedCube Fm h1 A S).B
  i h := liftOfSubset Fm h1 A h
  i_refl h f := chosenEmbeddedCube_embedding_injective Fm h1 A _ (chosenEmbeddedCube_embedding_liftOfSubset Fm h1 A h f)
  i_i h h' f := chosenEmbeddedCube_embedding_injective Fm h1 A _ (by rw [chosenEmbeddedCube_embedding_liftOfSubset, chosenEmbeddedCube_embedding_liftOfSubset, chosenEmbeddedCube_embedding_liftOfSubset])
  μ v hv := (chosenEmbeddedCube Fm h1 A _).v ⟨v, hv⟩
  i_μ h v hv := chosenEmbeddedCube_embedding_injective Fm h1 A _ (by rw [chosenEmbeddedCube_embedding_liftOfSubset, (chosenEmbeddedCube Fm h1 A _).ev, (chosenEmbeddedCube Fm h1 A _).ev])
  cube {S T} h := by
    have hc : (liftOfSubset Fm h1 A h).comp (chosenEmbeddedCube Fm h1 A S).j = (chosenEmbeddedCube Fm h1 A T).j := by
      ext x
      exact chosenEmbeddedCube_embedding_injective Fm h1 A T (by rw [AlgHom.comp_apply, chosenEmbeddedCube_embedding_liftOfSubset, (chosenEmbeddedCube Fm h1 A S).ej, (chosenEmbeddedCube Fm h1 A T).ej])
    have H2 : IsCube A (chosenEmbeddedCube Fm h1 A T).B ((liftOfSubset Fm h1 A h).comp (chosenEmbeddedCube Fm h1 A S).j) (chosenEmbeddedCube Fm h1 A T).v
        (fun a => variableBoundExponent a.1) := by rw [hc]; exact (chosenEmbeddedCube Fm h1 A T).cube
    exact h2 A (chosenEmbeddedCube Fm h1 A S).B (chosenEmbeddedCube Fm h1 A T).B (chosenEmbeddedCube Fm h1 A S).j (liftOfSubset Fm h1 A h) ↥S ↥(T \ S) ↥T
      (sumSdiffEquiv h) (chosenEmbeddedCube Fm h1 A S).v (chosenEmbeddedCube Fm h1 A T).v (fun a => variableBoundExponent a.1) (chosenEmbeddedCube Fm h1 A S).cube H2
      (fun a => chosenEmbeddedCube_embedding_injective Fm h1 A T (by rw [chosenEmbeddedCube_embedding_liftOfSubset, (chosenEmbeddedCube Fm h1 A S).ev, (chosenEmbeddedCube Fm h1 A T).ev]; rfl))

end
end EmbeddedCubes

theorem existsCubeSystem_of_isCubeRefl_of_isCubeOfComp (Fm : CubeFamilyProperties vk) (h1 : IsCubeRefl vk) (h2 : IsCubeOfComp vk) : ExistsCubeSystem vk :=
  fun A => ⟨EmbeddedCubes.cubeSystem Fm h1 h2 A, EmbeddedCubes.chosenEmbeddedCube_frame_empty Fm h1 A⟩

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
