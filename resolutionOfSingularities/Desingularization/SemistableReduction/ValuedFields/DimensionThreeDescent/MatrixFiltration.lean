import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.GeneratorMembership
open scoped Topology
open MvPolynomial Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.DefectDescent
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.ReducedBasisExtension

section
variable {κ : Type u} [Field κ] {m : ℕ}

lemma filtration_zero_eq_one (T : Tower κ m 0) {R : Type u} [CommRing R] [Algebra κ R]
    {g : Matrix (Fin m) (Fin m) R} (hg : g ∈ T.image R) : g = 1 := by
  obtain ⟨x, rfl⟩ := hg
  have hx : x = fun i => Algebra.ofId κ R ((0 : Fin 0 → κ) i) := funext fun i => i.elim0
  have h0 := T.zero
  ext a l
  show aeval x (T.S a l) = (1 : Matrix (Fin m) (Fin m) R) a l
  have h1 := congrFun (congrFun h0 a) l
  rw [Matrix.map_apply] at h1
  rw [hx, ← algebraMap_aeval, h1]
  by_cases h : a = l
  · subst h
    simp
  · simp [Matrix.one_apply_ne h]

lemma aeval_mem {R : Type u} [CommRing R] [Algebra κ R] (S' : Subring R)
    (hk : ∀ k, algebraMap κ R k ∈ S') {σ : Type*} (x : σ → R) (hx : ∀ i, x i ∈ S')
    (f : MvPolynomial σ κ) : aeval x f ∈ S' := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C]
    exact hk a
  | add f g hf hg =>
    rw [map_add]
    exact S'.add_mem hf hg
  | mul_X f i hf =>
    rw [map_mul, aeval_X]
    exact S'.mul_mem hf (hx i)

lemma upperTriangular_of_mem_filtration {n : ℕ} (T : Tower κ m n) {R : Type u} [CommRing R] [Algebra κ R]
    (x : Fin n → R) : IsUpperTriangular (T.S.map (aeval x)) :=
  ⟨fun a => by simp [Matrix.map_apply, T.ut.1 a], fun a l h => by
    simp [Matrix.map_apply, T.ut.2 a l h]⟩

lemma mem_filtration_iff {n : ℕ} (T : Tower κ m n) {R : Type u} [CommRing R] [Algebra κ R]
    (x : Fin n → R) (i : Fin n) : aeval (entry (T.S.map (aeval x))) (T.ξ i) = x i := by
  have h : entry (T.S.map (aeval x)) = fun z => aeval x (entry T.S z) := rfl
  rw [h, ← algebraMap_aeval, T.retr i, aeval_X]

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {m : ℕ}

lemma bounded_reduction (M : Matrix (Fin m) (Fin m) E) (hMt : IsLowerTriangular M) (hMd : ∀ a, M a a ≠ 0)
    (I : Set (MvPolynomial (Fin m) E)) (hIb : BoundedDegree I) : BoundedDegree (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.reduction M I) := by
  have hfd := finiteDimensional_space M hMt hMd I hIb
  obtain ⟨d, G, β, hGV, hGc, hGp, hGsp⟩ := exists_reduced_basis _ _ hfd le_rfl
  choose Gt hGt using fun s => lift_integers (G s) (hGc s)
  exact bddAbove_reduction M I G Gt β hGt fun Q hQ => hGsp Q hQ

end
end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.DefectDescent
