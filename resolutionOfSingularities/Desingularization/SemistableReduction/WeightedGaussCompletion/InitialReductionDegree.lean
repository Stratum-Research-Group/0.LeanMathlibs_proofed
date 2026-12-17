import Desingularization.SemistableReduction.WeightedGaussCompletion.CharacterLimitSubring
open scoped Topology
open MvPolynomial Filter

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.DescentToLimitSubring
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AdditivePolynomials.PivotBasis

section
variable {κ : Type u} [Field κ] {m : ℕ}

lemma eq_one_of_mem_points_of_length_zero (T : UnipotentTower κ m 0) {R : Type u} [CommRing R] [Algebra κ R]
    {g : Matrix (Fin m) (Fin m) R} (hg : g ∈ T.points R) : g = 1 := by
  obtain ⟨x, rfl⟩ := hg
  have hx : x = fun i => Algebra.ofId κ R ((0 : Fin 0 → κ) i) := funext fun i => i.elim0
  have h0 := T.zero
  ext a l
  show aeval x (T.S a l) = (1 : Matrix (Fin m) (Fin m) R) a l
  have h1 := congrFun (congrFun h0 a) l
  rw [Matrix.map_apply] at h1
  rw [hx, ← map_aeval, h1]
  by_cases h : a = l
  · subst h; simp
  · simp [Matrix.one_apply_ne h]

lemma aeval_mem_of_algebraMap_mem {R : Type u} [CommRing R] [Algebra κ R] (S' : Subring R)
    (hk : ∀ k, algebraMap κ R k ∈ S') {σ : Type*} (x : σ → R) (hx : ∀ i, x i ∈ S')
    (f : MvPolynomial σ κ) : aeval x f ∈ S' := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact hk a
  | add f g hf hg => rw [map_add]; exact S'.add_mem hf hg
  | mul_X f i hf => rw [map_mul, aeval_X]; exact S'.mul_mem hf (hx i)

lemma isUnitriangular_matrix_map {n : ℕ} (T : UnipotentTower κ m n) {R : Type u} [CommRing R] [Algebra κ R]
    (x : Fin n → R) : IsUnitriangular (T.S.map (aeval x)) :=
  ⟨fun a => by simp [Matrix.map_apply, T.ut.1 a], fun a l h => by
    simp [Matrix.map_apply, T.ut.2 a l h]⟩

lemma aeval_coordinates_matrix_map {n : ℕ} (T : UnipotentTower κ m n) {R : Type u} [CommRing R] [Algebra κ R]
    (x : Fin n → R) (i : Fin n) : aeval (entries (T.S.map (aeval x))) (T.ξ i) = x i := by
  have : entries (T.S.map (aeval x)) = fun z => aeval x (entries T.S z) := rfl
  rw [this, ← map_aeval, T.retr i, aeval_X]

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {m : ℕ}

lemma boundedTotalDegree_initialReductions (M : Matrix (Fin m) (Fin m) E) (hMt : IsLowerTriangular M) (hMd : ∀ a, M a a ≠ 0)
    (I : Set (MvPolynomial (Fin m) E)) (hIb : BoundedTotalDegree I) : BoundedTotalDegree (initialReductions M I) := by
  have hfd := finiteDimensional_comap_linearSubst_span M hMt hMd I hIb
  obtain ⟨d, G, β, hGV, hGc, hGp, hGsp⟩ := hasPivotBasis_of_finrank_le _ _ hfd le_rfl
  choose Gt hGt using fun s => exists_map_subtype_eq_of_norm_coeff_le_one (G s) (hGc s)
  exact Desingularization.SemistableReduction.AdditivePolynomials.PivotBasis.boundedTotalDegree_initialReductions M I G Gt β hGt fun Q hQ => hGsp Q hQ

end
end Desingularization.SemistableReduction.AdditivePolynomials.DescentToLimitSubring
