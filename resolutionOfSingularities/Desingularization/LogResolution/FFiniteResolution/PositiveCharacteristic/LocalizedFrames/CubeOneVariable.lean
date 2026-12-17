import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.AdjoinVariables
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
open Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables (Variable)
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

namespace SingleVariableCube

abbrev singleVar : Variable := Sum.inl 0

theorem singleVar_mem_singleton : singleVar ∈ ({singleVar} : Finset Variable) := Finset.mem_singleton_self _

end SingleVariableCube

open Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.EmbeddedCubes Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.SingleVariableCube in
theorem existsCubeOneVariable_of_familyProperties (Fm : FamilyProperties k) : ExistsCubeOneVariable k := by
  intro A N hN
  let S : Finset Variable := {singleVar}
  let f : Unit → ↥S := fun _ => ⟨singleVar, singleVar_mem_singleton⟩
  have hf : Function.Injective f := fun a b _ => Subsingleton.elim a b
  have hgen : IntermediateField.adjoin k (Set.range (toAdjoinVarsField A S) ∪ Set.range (adjoinVar A S ∘ f)) = ⊤ := by
    have hr : Set.range (adjoinVar A S ∘ f) = Set.range (adjoinVar A S) := by
      ext y
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨f a, rfl⟩
      · rintro ⟨⟨a, ha⟩, rfl⟩
        have h : a = singleVar := Finset.mem_singleton.1 ha
        subst h
        exact ⟨(), rfl⟩
    rw [hr]
    exact adjoin_range_union_eq_top A S
  obtain ⟨j', F', c', pp, hc⟩ := Fm.cubeEx A (adjoinVarsField A S) (toAdjoinVarsField A S) Unit (adjoinVar A S ∘ f) (fun _ => N) (fun _ => hN)
    ((algebraicIndependent_adjoinVar A S).comp f hf) hgen
  exact ⟨⟨adjoinVarsField A S, j', F', c', pp⟩, toAdjoinVarsField A S, adjoinVar A S (f ()), hc⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
