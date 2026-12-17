import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalDominatingModels.AdjoinedVariableFields
open scoped BigOperators
namespace Desingularization.SemistableReduction.Cubes
namespace CubeSystemExtension
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
open Desingularization.Patching (Variable)
universe u
variable {k : Type u} [Field k]

noncomputable section

structure EmbeddedCube (A : LocalizedFrame k) (S : Finset Desingularization.Patching.Variable) where
  B : LocalizedFrame k
  e : B.K →ₐ[k] ambientField A
  j : A.K →ₐ[k] B.K
  v : ↥S → B.K
  rng : ∀ x, e x ∈ adjoinVarsField A S
  srj : ∀ y ∈ adjoinVarsField A S, ∃ x, e x = y
  ej : ∀ x, e (j x) = algebraMap A.K (ambientField A) x
  ev : ∀ a, e (v a) = ambientVar A a.1
  cube : IsCube A B j v (fun a => varExponent a.1)

theorem exists_algebraMap_eq_of_mem_adjoinVarsField_empty (A : LocalizedFrame k) {y : ambientField A} (hy : y ∈ adjoinVarsField A ∅) : ∃ x : A.K, algebraMap A.K (ambientField A) x = y := by
  have hle : adjoinVarsField A ∅ ≤ (IsScalarTower.toAlgHom k A.K (ambientField A)).fieldRange := by
    unfold adjoinVarsField
    rw [IntermediateField.adjoin_le_iff]
    rintro z (⟨x, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨x, rfl⟩
    · simp at ha
  exact hle hy

theorem exists_embeddedCube [Desingularization.PerfectBaseField k] (Fm : CubeTorusBallProperties k) (h1 : CubeOfEmpty k) (A : LocalizedFrame k) (S : Finset Desingularization.Patching.Variable) :
    ∃ P : EmbeddedCube A S, S = ∅ → P.B = A := by
  by_cases hS : S = ∅
  · subst hS
    have : IsEmpty ↥(∅ : Finset Desingularization.Patching.Variable) := ⟨fun a => Finset.notMem_empty _ a.2⟩
    refine ⟨⟨A, IsScalarTower.toAlgHom k A.K (ambientField A), AlgHom.id k A.K, fun a => isEmptyElim a,
      fun x => algebraMap_mem_adjoinVarsField A ∅ x, fun y hy => exists_algebraMap_eq_of_mem_adjoinVarsField_empty A hy, fun x => rfl, fun a => isEmptyElim a,
      h1 A _ _ _⟩, fun _ => rfl⟩
  · obtain ⟨j', F', c', pp, hc⟩ := Fm.cubeEx A (adjoinVarsField A S) (baseInclusion A S) (↥S) (adjoinVar A S) (fun a => varExponent a.1)
      (fun a => by rcases a with ⟨(_ | ⟨_, _⟩), _⟩ <;> simp [varExponent]) (algebraicIndependent_adjoinVar A S) (adjoin_baseInclusion_adjoinVar_eq_top A S)
    exact ⟨⟨⟨adjoinVarsField A S, j', F', c', pp⟩, (adjoinVarsField A S).val, baseInclusion A S, adjoinVar A S, fun x => x.2,
      fun y hy => ⟨⟨y, hy⟩, rfl⟩, fun x => rfl, fun a => rfl, hc⟩, fun h => (hS h).elim⟩

variable [Desingularization.PerfectBaseField k] (Fm : CubeTorusBallProperties k) (h1 : CubeOfEmpty k) (A : LocalizedFrame k)

def chosenExtension (S : Finset Desingularization.Patching.Variable) : EmbeddedCube A S := Classical.choose (exists_embeddedCube Fm h1 A S)

theorem chosenExtension_empty_cubeFrame : (chosenExtension Fm h1 A ∅).B = A := Classical.choose_spec (exists_embeddedCube Fm h1 A ∅) rfl

theorem chosenExtension_embedding_injective (S : Finset Desingularization.Patching.Variable) : Function.Injective (chosenExtension Fm h1 A S).e := (chosenExtension Fm h1 A S).e.toRingHom.injective

def mapOfSubset {S T : Finset Desingularization.Patching.Variable} (h : S ⊆ T) : (chosenExtension Fm h1 A S).B.K →ₐ[k] (chosenExtension Fm h1 A T).B.K :=
  (AlgEquiv.ofInjectiveField (chosenExtension Fm h1 A T).e).symm.toAlgHom.comp
    ((chosenExtension Fm h1 A S).e.codRestrict (chosenExtension Fm h1 A T).e.range (fun x => by
      obtain ⟨y, hy⟩ := (chosenExtension Fm h1 A T).srj _ (adjoinVarsField_mono A h ((chosenExtension Fm h1 A S).rng x))
      exact ⟨y, hy⟩))

theorem chosenExtension_embedding_mapOfSubset {S T : Finset Desingularization.Patching.Variable} (h : S ⊆ T) (x : (chosenExtension Fm h1 A S).B.K) :
    (chosenExtension Fm h1 A T).e (mapOfSubset Fm h1 A h x) = (chosenExtension Fm h1 A S).e x := by
  have := congrArg Subtype.val ((AlgEquiv.ofInjectiveField (chosenExtension Fm h1 A T).e).apply_symm_apply
    ((chosenExtension Fm h1 A S).e.codRestrict (chosenExtension Fm h1 A T).e.range (fun x => by
      obtain ⟨y, hy⟩ := (chosenExtension Fm h1 A T).srj _ (adjoinVarsField_mono A h ((chosenExtension Fm h1 A S).rng x))
      exact ⟨y, hy⟩) x))
  exact this

end
end CubeSystemExtension
end Desingularization.SemistableReduction.Cubes
