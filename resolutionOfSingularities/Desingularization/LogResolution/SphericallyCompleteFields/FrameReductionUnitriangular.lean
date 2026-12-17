import Desingularization.LogResolution.SphericallyCompleteFields.CharacterLimitSubring
open scoped Topology
open MvPolynomial Filter

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials.PivotBasis

section
variable {κ : Type u} [Field κ] {m : ℕ}

lemma eq_one_of_mem_points_of_zero_coords (T : UnipotentCoordinateTower κ m 0) {R : Type u} [CommRing R] [Algebra κ R]
    {g : Matrix (Fin m) (Fin m) R} (hg : g ∈ T.points R) : g = 1 := by
  obtain ⟨x, rfl⟩ := hg
  have hx : x = fun i => Algebra.ofId κ R ((0 : Fin 0 → κ) i) := funext fun i => i.elim0
  have h0 := T.zero
  ext a l
  show aeval x (T.S a l) = (1 : Matrix (Fin m) (Fin m) R) a l
  have h1 := congrFun (congrFun h0 a) l
  rw [Matrix.map_apply] at h1
  rw [hx, ← algHom_aeval, h1]
  by_cases h : a = l
  · subst h; simp
  · simp [Matrix.one_apply_ne h]

lemma aeval_mem_subring {R : Type u} [CommRing R] [Algebra κ R] (S' : Subring R)
    (hk : ∀ k, algebraMap κ R k ∈ S') {σ : Type*} (x : σ → R) (hx : ∀ i, x i ∈ S')
    (f : MvPolynomial σ κ) : aeval x f ∈ S' := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact hk a
  | add f g hf hg => rw [map_add]; exact S'.add_mem hf hg
  | mul_X f i hf => rw [map_mul, aeval_X]; exact S'.mul_mem hf (hx i)

lemma isLowerUnitriangular_matrix_map_aeval {n : ℕ} (T : UnipotentCoordinateTower κ m n) {R : Type u} [CommRing R] [Algebra κ R]
    (x : Fin n → R) : IsLowerUnitriangular (T.S.map (aeval x)) :=
  ⟨fun a => by simp [Matrix.map_apply, T.ut.1 a], fun a l h => by
    simp [Matrix.map_apply, T.ut.2 a l h]⟩

lemma coord_aeval_entries_matrix_map {n : ℕ} (T : UnipotentCoordinateTower κ m n) {R : Type u} [CommRing R] [Algebra κ R]
    (x : Fin n → R) (i : Fin n) : aeval (entries (T.S.map (aeval x))) (T.ξ i) = x i := by
  have : entries (T.S.map (aeval x)) = fun z => aeval x (entries T.S z) := rfl
  rw [this, ← algHom_aeval, T.retr i, aeval_X]

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {m : ℕ}

lemma totalDegreeBounded_frameReduction (M : Matrix (Fin m) (Fin m) E) (hMt : IsLowerTriangular M) (hMd : ∀ a, M a a ≠ 0)
    (I : Set (MvPolynomial (Fin m) E)) (hIb : TotalDegreeBounded I) : TotalDegreeBounded (frameReduction M I) := by
  have hfd := finiteDimensional_comap_linearSubst_span M hMt hMd I hIb
  obtain ⟨d, G, β, hGV, hGc, hGp, hGsp⟩ := hasPivotBasis_of_finrank_le _ _ hfd le_rfl
  choose Gt hGt using fun s => exists_map_subtype_eq_of_norm_coeff_le_one (G s) (hGc s)
  exact Desingularization.LogResolution.AdditivePolynomials.PivotBasis.totalDegreeBounded_frameReduction M I G Gt β hGt fun Q hQ => hGsp Q hQ

end
end Desingularization.LogResolution.AdditivePolynomials.LiftedCoefficientDescent
