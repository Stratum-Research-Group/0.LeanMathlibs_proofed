import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.FiniteUniformizedExtension
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
namespace Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield

open MvPolynomial

theorem exists_generators_relations_of_essFiniteType {Eb K : Type*} [Field Eb] [Field K] [Algebra Eb K] (h : Algebra.EssFiniteType Eb K) :
    ∃ (n : ℕ) (x : Fin n → K), IntermediateField.adjoin Eb (Set.range x) = ⊤ ∧
      ∃ (r : ℕ) (G : Fin r → MvPolynomial (Fin n) Eb),
        RingHom.ker (aeval x : MvPolynomial (Fin n) Eb →ₐ[Eb] K) = Ideal.span (Set.range G) := by
  obtain ⟨s, hs⟩ := (IntermediateField.essFiniteType_iff (F := Eb) (E := K) (K := ⊤)).mp
    (Algebra.EssFiniteType.of_surjective
      (IntermediateField.topEquiv (F := Eb) (E := K)).symm.toAlgHom (AlgEquiv.surjective _))
  refine ⟨s.card, fun i => (s.equivFin.symm i : K), ?_, ?_⟩
  · rw [eq_top_iff, ← hs]
    apply IntermediateField.adjoin.mono
    intro y hy
    exact ⟨s.equivFin ⟨y, hy⟩, by simp⟩
  · obtain ⟨t, ht⟩ := (IsNoetherian.noetherian (RingHom.ker (aeval (fun i => (s.equivFin.symm i : K)) :
      MvPolynomial (Fin s.card) Eb →ₐ[Eb] K)) : Submodule.FG _)
    refine ⟨t.card, fun j => (t.equivFin.symm j : MvPolynomial (Fin s.card) Eb), ?_⟩
    rw [← ht, Ideal.span]
    congr 1
    ext y
    constructor
    · intro hy
      exact ⟨t.equivFin ⟨y, hy⟩, by simp⟩
    · rintro ⟨j, rfl⟩
      exact (t.equivFin.symm j).2

end Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield
