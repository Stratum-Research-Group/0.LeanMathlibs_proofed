import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonicRootAeval
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] {l : ℕ} (t : Fin l → K'ˣ) (C : Subalgebra k K)

def adjoinVariables : Subalgebra k K' := Algebra.adjoin k ((mapToExtensionField (K' := K') C : Set K') ∪ Set.range (fun i => (t i : K')))

noncomputable def mvPolynomialEvalHom : MvPolynomial (Fin l) C →+* K' :=
  MvPolynomial.eval₂Hom ((algebraMap K K').comp C.val.toRingHom) (fun i => (t i : K'))

theorem mvPolynomialEvalHom_eq_aeval_map (Q : MvPolynomial (Fin l) C) :
    mvPolynomialEvalHom t C Q = MvPolynomial.aeval (fun i => (t i : K')) (MvPolynomial.map C.val.toRingHom Q) := by
  rw [mvPolynomialEvalHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]

theorem mvPolynomialEvalHom_mem_adjoinVariables (Q : MvPolynomial (Fin l) C) : mvPolynomialEvalHom t C Q ∈ adjoinVariables t C := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    simp only [mvPolynomialEvalHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, RingHom.coe_comp]
    exact Algebra.subset_adjoin (Or.inl ⟨(a : K), a.2, rfl⟩)
  | add f g hf hg => rw [map_add]; exact (adjoinVariables t C).add_mem hf hg
  | mul_X f i hf =>
    rw [map_mul]
    refine (adjoinVariables t C).mul_mem hf ?_
    simp only [mvPolynomialEvalHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

theorem exists_mvPolynomialEvalHom_eq_of_mem_adjoinVariables (y : K') (hy : y ∈ adjoinVariables t C) : ∃ Q : MvPolynomial (Fin l) C, mvPolynomialEvalHom t C Q = y := by
  let S : Subalgebra k K' :=
    { carrier := Set.range (mvPolynomialEvalHom t C)
      mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul _ _ _⟩
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add _ _ _⟩
      algebraMap_mem' := fun c => ⟨MvPolynomial.C (algebraMap k C c), by
        simp only [mvPolynomialEvalHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, RingHom.coe_comp]
        show algebraMap K K' ((algebraMap k C c : C) : K) = _
        rw [Subalgebra.coe_algebraMap, ← IsScalarTower.algebraMap_apply]⟩ }
  have hle : adjoinVariables t C ≤ S := by
    apply Algebra.adjoin_le
    rintro _ (⟨a, ha, rfl⟩ | ⟨i, rfl⟩)
    · refine ⟨MvPolynomial.C ⟨a, ha⟩, ?_⟩
      simp only [mvPolynomialEvalHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, RingHom.coe_comp]
      rfl
    · exact ⟨MvPolynomial.X i, by simp [mvPolynomialEvalHom]⟩
  exact hle hy

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
