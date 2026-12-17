import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalDominatingModels.EmbeddedCubes
open scoped BigOperators
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
open Desingularization.Patching (Variable)
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

namespace CubeSystemExtension
noncomputable section

def sumSdiffEquiv {S T : Finset Desingularization.Patching.Variable} (h : S ⊆ T) : ↥S ⊕ ↥(T \ S) ≃ ↥T where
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

variable (Fm : CubeTorusBallProperties k) (h1 : CubeOfEmpty k) (h2 : IsCubeOfComp k) (A : LocalizedFrame k)

def cubeSystem : CubeSystem k where
  A S := (chosenExtension Fm h1 A S).B
  i h := mapOfSubset Fm h1 A h
  i_refl h f := chosenExtension_embedding_injective Fm h1 A _ (chosenExtension_embedding_mapOfSubset Fm h1 A h f)
  i_i h h' f := chosenExtension_embedding_injective Fm h1 A _ (by rw [chosenExtension_embedding_mapOfSubset, chosenExtension_embedding_mapOfSubset, chosenExtension_embedding_mapOfSubset])
  μ v hv := (chosenExtension Fm h1 A _).v ⟨v, hv⟩
  i_μ h v hv := chosenExtension_embedding_injective Fm h1 A _ (by rw [chosenExtension_embedding_mapOfSubset, (chosenExtension Fm h1 A _).ev, (chosenExtension Fm h1 A _).ev])
  cube {S T} h := by
    have hc : (mapOfSubset Fm h1 A h).comp (chosenExtension Fm h1 A S).j = (chosenExtension Fm h1 A T).j := by
      ext x
      exact chosenExtension_embedding_injective Fm h1 A T (by rw [AlgHom.comp_apply, chosenExtension_embedding_mapOfSubset, (chosenExtension Fm h1 A S).ej, (chosenExtension Fm h1 A T).ej])
    have H2 : IsCube A (chosenExtension Fm h1 A T).B ((mapOfSubset Fm h1 A h).comp (chosenExtension Fm h1 A S).j) (chosenExtension Fm h1 A T).v
        (fun a => varExponent a.1) := by rw [hc]; exact (chosenExtension Fm h1 A T).cube
    exact h2 A (chosenExtension Fm h1 A S).B (chosenExtension Fm h1 A T).B (chosenExtension Fm h1 A S).j (mapOfSubset Fm h1 A h) ↥S ↥(T \ S) ↥T
      (sumSdiffEquiv h) (chosenExtension Fm h1 A S).v (chosenExtension Fm h1 A T).v (fun a => varExponent a.1) (chosenExtension Fm h1 A S).cube H2
      (fun a => chosenExtension_embedding_injective Fm h1 A T (by rw [chosenExtension_embedding_mapOfSubset, (chosenExtension Fm h1 A S).ev, (chosenExtension Fm h1 A T).ev]; rfl))

end
end CubeSystemExtension

theorem existsCubeSystem_of_cubeOfEmpty (Fm : CubeTorusBallProperties k) (h1 : CubeOfEmpty k) (h2 : IsCubeOfComp k) : ExistsCubeSystem k :=
  fun A => ⟨CubeSystemExtension.cubeSystem Fm h1 h2 A, CubeSystemExtension.chosenExtension_empty_cubeFrame Fm h1 A⟩

end Desingularization.SemistableReduction.Cubes
