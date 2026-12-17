import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.EmbeddedCube
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
open Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables (Variable)
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

namespace EmbeddedCubes
noncomputable section

def sumSdiffEquiv {S T : Finset Variable} (h : S ⊆ T) : ↥S ⊕ ↥(T \ S) ≃ ↥T where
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

variable (Fm : FamilyProperties k) (h1 : IsCubeSelfOfEmpty k) (h2 : CubeCancellation k) (A : LocalizedFrame k)

def cubeSystem : CubeSystem k where
  A S := (chosenEmbeddedCube Fm h1 A S).B
  i h := embeddedCubeMap Fm h1 A h
  i_refl h f := embedding_injective Fm h1 A _ (embedding_embeddedCubeMap Fm h1 A h f)
  i_i h h' f := embedding_injective Fm h1 A _ (by rw [embedding_embeddedCubeMap, embedding_embeddedCubeMap, embedding_embeddedCubeMap])
  μ v hv := (chosenEmbeddedCube Fm h1 A _).v ⟨v, hv⟩
  i_μ h v hv := embedding_injective Fm h1 A _ (by rw [embedding_embeddedCubeMap, (chosenEmbeddedCube Fm h1 A _).ev, (chosenEmbeddedCube Fm h1 A _).ev])
  cube {S T} h := by
    have hc : (embeddedCubeMap Fm h1 A h).comp (chosenEmbeddedCube Fm h1 A S).j = (chosenEmbeddedCube Fm h1 A T).j := by
      ext x
      exact embedding_injective Fm h1 A T (by rw [AlgHom.comp_apply, embedding_embeddedCubeMap, (chosenEmbeddedCube Fm h1 A S).ej, (chosenEmbeddedCube Fm h1 A T).ej])
    have H2 : IsCube A (chosenEmbeddedCube Fm h1 A T).B ((embeddedCubeMap Fm h1 A h).comp (chosenEmbeddedCube Fm h1 A S).j) (chosenEmbeddedCube Fm h1 A T).v
        (fun a => variableExponent a.1) := by rw [hc]; exact (chosenEmbeddedCube Fm h1 A T).cube
    exact h2 A (chosenEmbeddedCube Fm h1 A S).B (chosenEmbeddedCube Fm h1 A T).B (chosenEmbeddedCube Fm h1 A S).j (embeddedCubeMap Fm h1 A h) ↥S ↥(T \ S) ↥T
      (sumSdiffEquiv h) (chosenEmbeddedCube Fm h1 A S).v (chosenEmbeddedCube Fm h1 A T).v (fun a => variableExponent a.1) (chosenEmbeddedCube Fm h1 A S).cube H2
      (fun a => embedding_injective Fm h1 A T (by rw [embedding_embeddedCubeMap, (chosenEmbeddedCube Fm h1 A S).ev, (chosenEmbeddedCube Fm h1 A T).ev]; rfl))

end
end EmbeddedCubes

theorem existsCubeSystem_of_cubeCancellation (Fm : FamilyProperties k) (h1 : IsCubeSelfOfEmpty k) (h2 : CubeCancellation k) : ExistsCubeSystem k :=
  fun A => ⟨EmbeddedCubes.cubeSystem Fm h1 h2 A, EmbeddedCubes.chosenEmbeddedCube_frame_empty Fm h1 A⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
