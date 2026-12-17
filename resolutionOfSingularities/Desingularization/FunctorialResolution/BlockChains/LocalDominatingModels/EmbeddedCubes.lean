import Desingularization.SemistableReduction.LocalDominatingModels.EmbeddedCubes
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.AdjoinedVariableFields
open scoped BigOperators
namespace Desingularization.SemistableReduction.Cubes
namespace CubeSystemExtension
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
open Desingularization.Patching (Variable)
universe u
variable {k : Type u} [Field k]

noncomputable section

structure _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.EmbeddedCube (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (S : Finset Desingularization.Patching.Variable) where
  B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k
  e : B.K →ₐ[k] _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.ambientField A
  j : A.K →ₐ[k] B.K
  v : ↥S → B.K
  rng : ∀ x, e x ∈ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoinVarsField A S
  srj : ∀ y ∈ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoinVarsField A S, ∃ x, e x = y
  ej : ∀ x, e (j x) = algebraMap A.K (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.ambientField A) x
  ev : ∀ a, e (v a) = _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.ambientVar A a.1
  cube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B j v (fun a => varExponent a.1)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.exists_algebraMap_eq_of_mem_adjoinVarsField_empty (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {y : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.ambientField A} (hy : y ∈ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoinVarsField A ∅) : ∃ x : A.K, algebraMap A.K (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.ambientField A) x = y := by
  have hle : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoinVarsField A ∅ ≤ (IsScalarTower.toAlgHom k A.K (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.ambientField A)).fieldRange := by
    unfold _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoinVarsField
    rw [IntermediateField.adjoin_le_iff]
    rintro z (⟨x, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨x, rfl⟩
    · simp at ha
  exact hle hy

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.exists_embeddedCube [Desingularization.PerfectBaseField k] (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (h1 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeOfEmpty k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (S : Finset Desingularization.Patching.Variable) :
    ∃ P : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.EmbeddedCube A S, S = ∅ → P.B = A := by
  by_cases hS : S = ∅
  · subst hS
    have : IsEmpty ↥(∅ : Finset Desingularization.Patching.Variable) := ⟨fun a => Finset.notMem_empty _ a.2⟩
    refine ⟨⟨A, IsScalarTower.toAlgHom k A.K (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.ambientField A), AlgHom.id k A.K, fun a => isEmptyElim a,
      fun x => _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.algebraMap_mem_adjoinVarsField A ∅ x, fun y hy => _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.exists_algebraMap_eq_of_mem_adjoinVarsField_empty A hy, fun x => rfl, fun a => isEmptyElim a,
      h1 A _ _ _⟩, fun _ => rfl⟩
  · obtain ⟨j', F', c', pp, hc⟩ := Fm.cubeEx A (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoinVarsField A S) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.baseInclusion A S) (↥S) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoinVar A S) (fun a => varExponent a.1)
      (fun a => by rcases a with ⟨(_ | ⟨_, _⟩), _⟩ <;> simp [varExponent]) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.algebraicIndependent_adjoinVar A S) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoin_baseInclusion_adjoinVar_eq_top A S)
    exact ⟨⟨⟨_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoinVarsField A S, j', F', c', pp⟩, (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoinVarsField A S).val, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.baseInclusion A S, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoinVar A S, fun x => x.2,
      fun y hy => ⟨⟨y, hy⟩, rfl⟩, fun x => rfl, fun a => rfl, hc⟩, fun h => (hS h).elim⟩

variable [Desingularization.PerfectBaseField k] (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (h1 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeOfEmpty k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k)

def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension (S : Finset Desingularization.Patching.Variable) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.EmbeddedCube A S := Classical.choose (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.exists_embeddedCube Fm h1 A S)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension_empty_cubeFrame : (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension Fm h1 A ∅).B = A := Classical.choose_spec (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.exists_embeddedCube Fm h1 A ∅) rfl

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension_embedding_injective (S : Finset Desingularization.Patching.Variable) : Function.Injective (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension Fm h1 A S).e := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension Fm h1 A S).e.toRingHom.injective

def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.mapOfSubset {S T : Finset Desingularization.Patching.Variable} (h : S ⊆ T) : (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension Fm h1 A S).B.K →ₐ[k] (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension Fm h1 A T).B.K :=
  (AlgEquiv.ofInjectiveField (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension Fm h1 A T).e).symm.toAlgHom.comp
    ((_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension Fm h1 A S).e.codRestrict (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension Fm h1 A T).e.range (fun x => by
      obtain ⟨y, hy⟩ := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension Fm h1 A T).srj _ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoinVarsField_mono A h ((_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension Fm h1 A S).rng x))
      exact ⟨y, hy⟩))

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension_embedding_mapOfSubset {S T : Finset Desingularization.Patching.Variable} (h : S ⊆ T) (x : (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension Fm h1 A S).B.K) :
    (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension Fm h1 A T).e (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.mapOfSubset Fm h1 A h x) = (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension Fm h1 A S).e x := by
  have := congrArg Subtype.val ((AlgEquiv.ofInjectiveField (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension Fm h1 A T).e).apply_symm_apply
    ((_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension Fm h1 A S).e.codRestrict (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension Fm h1 A T).e.range (fun x => by
      obtain ⟨y, hy⟩ := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension Fm h1 A T).srj _ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.adjoinVarsField_mono A h ((_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystemExtension.chosenExtension Fm h1 A S).rng x))
      exact ⟨y, hy⟩) x))
  exact this

end
end CubeSystemExtension
end Desingularization.SemistableReduction.Cubes
