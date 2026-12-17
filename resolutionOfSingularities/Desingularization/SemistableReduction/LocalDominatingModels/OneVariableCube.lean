import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalDominatingModels.AdjoinedVariableFields
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
open Desingularization.Patching (Variable)
namespace Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

namespace SingleVariableCube

abbrev singleVar : Desingularization.Patching.Variable := Sum.inl 0

theorem singleVar_mem_singleton : singleVar ∈ ({singleVar} : Finset Desingularization.Patching.Variable) := Finset.mem_singleton_self _

end SingleVariableCube

open Desingularization.SemistableReduction.Cubes.CubeSystemExtension Desingularization.SemistableReduction.Cubes.SingleVariableCube in
theorem existsOneVariableCube_of_cubeFamily (Fm : CubeTorusBallProperties k) : ExistsOneVariableCube k := by
  intro A N hN
  let S : Finset Desingularization.Patching.Variable := {singleVar}
  let f : Unit → ↥S := fun _ => ⟨singleVar, singleVar_mem_singleton⟩
  have hf : Function.Injective f := fun a b _ => Subsingleton.elim a b
  have hgen : IntermediateField.adjoin k (Set.range (baseInclusion A S) ∪ Set.range (adjoinVar A S ∘ f)) = ⊤ := by
    have hr : Set.range (adjoinVar A S ∘ f) = Set.range (adjoinVar A S) := by
      ext y
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨f a, rfl⟩
      · rintro ⟨⟨a, ha⟩, rfl⟩
        have : a = singleVar := Finset.mem_singleton.1 ha
        subst this
        exact ⟨(), rfl⟩
    rw [hr]
    exact adjoin_baseInclusion_adjoinVar_eq_top A S
  obtain ⟨j', F', c', pp, hc⟩ := Fm.cubeEx A (adjoinVarsField A S) (baseInclusion A S) Unit (adjoinVar A S ∘ f) (fun _ => N) (fun _ => hN)
    ((algebraicIndependent_adjoinVar A S).comp f hf) hgen
  exact ⟨⟨adjoinVarsField A S, j', F', c', pp⟩, baseInclusion A S, adjoinVar A S (f ()), hc⟩

end Desingularization.SemistableReduction.Cubes
