import Desingularization.SemistableReduction.LocalDominatingModels.OneVariableCube
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.AdjoinedVariableFields
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
open Desingularization.Patching (Variable)
namespace Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

namespace SingleVariableCube

end SingleVariableCube

open Desingularization.SemistableReduction.Cubes.CubeSystemExtension Desingularization.SemistableReduction.Cubes.SingleVariableCube in
theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.existsOneVariableCube_of_cubeFamily (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsOneVariableCube k := by
  intro A N hN
  let S : Finset Desingularization.Patching.Variable := {singleVar}
  let f : Unit → ↥S := fun _ => ⟨singleVar, singleVar_mem_singleton⟩
  have hf : Function.Injective f := fun a b _ => Subsingleton.elim a b
  have hgen : IntermediateField.adjoin k (Set.range (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.baseInclusion A S) ∪ Set.range (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoinVar A S ∘ f)) = ⊤ := by
    have hr : Set.range (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoinVar A S ∘ f) = Set.range (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoinVar A S) := by
      ext y
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨f a, rfl⟩
      · rintro ⟨⟨a, ha⟩, rfl⟩
        have : a = singleVar := Finset.mem_singleton.1 ha
        subst this
        exact ⟨(), rfl⟩
    rw [hr]
    exact _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoin_baseInclusion_adjoinVar_eq_top A S
  obtain ⟨j', F', c', pp, hc⟩ := Fm.cubeEx A (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoinVarsField A S) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.baseInclusion A S) Unit (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoinVar A S ∘ f) (fun _ => N) (fun _ => hN)
    ((_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.algebraicIndependent_adjoinVar A S).comp f hf) hgen
  exact ⟨⟨_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoinVarsField A S, j', F', c', pp⟩, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.baseInclusion A S, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoinVar A S (f ()), hc⟩

end Desingularization.SemistableReduction.Cubes
