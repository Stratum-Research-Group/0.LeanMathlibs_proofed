import Desingularization.SemistableReduction.AdditivePolynomials.ShiftedSectionCharacter
open MvPolynomial Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.CharacterSplitting

section
variable {κ : Type u} [Field κ] {m : ℕ}
variable {p : ℕ} {n : ℕ} (T : UnipotentTower κ m (1 + n)) {r e' : ℕ} (T₁ : UnipotentTower κ m (r + e'))
  (hsub : ∀ (R : Type u) [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R),
    g ∈ T₁.points R ↔ g ∈ T.points R ∧ aeval (entries g) (T.ξ (firstIndex n)) = 0)
  (c : MvPolynomial (Fin m × Fin m) κ) (hc : T.IsCharacter c) (d : Fin r → ℕ) (α : Fin r → ℕ → κ)
  (hc1 : ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ T₁.points R,
    aeval (entries g) c = additivePolyEval p d α fun l => aeval (entries g) (T₁.ξ (Fin.castAdd e' l)))
  (hp : p.Prime) [CharP κ p] (hPA : PolyMapToAnisotropicKernelConstant.{u} p) (han : IsAnisotropic p d α)
  (e : Fin r → Polynomial κ) (he0 : ∀ l, (e l).coeff 0 = 0)
  (he : ∀ l, mulDefect (sectionMatrix T (X 0 : MvPolynomial (Fin 2) κ)) (sectionMatrix T (X 1 : MvPolynomial (Fin 2) κ)) (subTowerCoord T T₁ l) =
        Polynomial.aeval (X 0 + X 1 : MvPolynomial (Fin 2) κ) (e l) -
          Polynomial.aeval (X 0 : MvPolynomial (Fin 2) κ) (e l) -
          Polynomial.aeval (X 1 : MvPolynomial (Fin 2) κ) (e l))

noncomputable def combinedCharacters : Fin (r + 1) → MvPolynomial (Fin m × Fin m) κ :=
  Fin.cons (T.ξ (firstIndex n)) (shiftedSubTowerCoord T T₁ e)

noncomputable def combinedAdditiveDegree : Fin (r + 1) → ℕ := Fin.cons (shiftedCharOnSection T c d α (p := p) e).natDegree d

noncomputable def combinedAdditiveCoeff : Fin (r + 1) → ℕ → κ :=
  Fin.cons (fun i => (shiftedCharOnSection T c d α (p := p) e).coeff (p ^ i)) α

include hsub hc hc1 hp hPA han he in
theorem isCharacter_combinedCharacters (l : Fin (r + 1)) : T.IsCharacter (combinedCharacters T T₁ e l) := by
  refine Fin.cases ?_ (fun l => ?_) l
  · simp only [combinedCharacters, Fin.cons_zero]; exact isCharacter_firstCoordinate T
  · simp only [combinedCharacters, Fin.cons_succ]; exact isCharacter_shiftedSubTowerCoord T T₁ hsub c hc d α hc1 hp hPA han e he l

include hsub hc hc1 hp hPA han he in
theorem aeval_eq_additivePolyEval_combinedCharacters {R : Type u} [CommRing R] [Algebra κ R] {g : Matrix (Fin m) (Fin m) R}
    (hg : g ∈ T.points R) :
    aeval (entries g) c = additivePolyEval p (combinedAdditiveDegree T c d α (p := p) e) (combinedAdditiveCoeff T c d α (p := p) e)
      (fun l => aeval (entries g) (combinedCharacters T T₁ e l)) := by
  rw [aeval_eq_shiftedCharOnSection_add_additivePolyEval T T₁ hsub c hc d α hc1 hp e hg,
    aeval_eq_sum_coeff_prime_pow_of_additive hp _ (aeval_add_shiftedCharOnSection T T₁ hsub c hc d α hc1 hp hPA han e he)]
  simp only [additivePolyEval, Fin.sum_univ_succ, combinedAdditiveDegree, combinedAdditiveCoeff, combinedCharacters, Fin.cons_zero, Fin.cons_succ]

theorem aeval_zero_of_coeff_zero {R : Type u} [CommRing R] [Algebra κ R] (l : Fin r) (he0 : ∀ l, (e l).coeff 0 = 0) :
    Polynomial.aeval (0 : R) (e l) = 0 := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, he0, map_zero]

noncomputable def complementCoord (j : Fin e') : MvPolynomial (Fin m × Fin m) κ :=
  aeval (entries (sectionAdjugateMulGeneric T)) (T₁.ξ (Fin.natAdd r j))

theorem aeval_complementCoord {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) (j : Fin e') :
    aeval (entries g) (complementCoord T T₁ j) = aeval (entries (sectionAdjugateMul T g)) (T₁.ξ (Fin.natAdd r j)) := aeval_aeval_sectionAdjugateMulGeneric T g _

noncomputable def combinedParamPoint {R : Type u} [CommRing R] [Algebra κ R] (v : Fin (r + 1) → R) (w : Fin e' → R) :
    Matrix (Fin m) (Fin m) R :=
  sectionMatrix T (v 0) * T₁.S.map (aeval (Fin.append (fun l => v l.succ + Polynomial.aeval (v 0) (e l)) w))

include hsub in
theorem combinedParamPoint_mem_points {R : Type u} [CommRing R] [Algebra κ R] (v : Fin (r + 1) → R) (w : Fin e' → R) :
    combinedParamPoint T T₁ e v w ∈ T.points R :=
  mul_mem_points T (sectionMatrix_mem_points T _) ((hsub R _).1 (matrix_map_aeval_mem_points T₁ _)).1

include hsub in
theorem coords_combinedParamPoint {R : Type u} [CommRing R] [Algebra κ R] (v : Fin (r + 1) → R) (w : Fin e' → R) :
    (∀ i, aeval (entries (combinedParamPoint T T₁ e v w)) (combinedCharacters T T₁ e i) = v i) ∧
      ∀ j, aeval (entries (combinedParamPoint T T₁ e v w)) (complementCoord T T₁ j) = w j := by
  have hk := (hsub R _).1 (matrix_map_aeval_mem_points T₁
    (Fin.append (fun l => v l.succ + Polynomial.aeval (v 0) (e l)) w))
  obtain ⟨h1, h2⟩ := sectionMatrix_mul_of_firstCoordinate_eq_zero T (v 0) hk.1 hk.2
  refine ⟨fun i => ?_, fun j => ?_⟩
  · refine Fin.cases ?_ (fun l => ?_) i
    · simp only [combinedCharacters, Fin.cons_zero]; exact h1
    · simp only [combinedCharacters, Fin.cons_succ]
      rw [aeval_shiftedSubTowerCoord, aeval_subTowerCoord, combinedParamPoint, h1, h2, aeval_coordinates_matrix_map_aeval, Fin.append_left]
      ring
  · rw [aeval_complementCoord, combinedParamPoint, h2, aeval_coordinates_matrix_map_aeval, Fin.append_right]

include hsub in
theorem eq_combinedParamPoint {R : Type u} [CommRing R] [Algebra κ R] {g : Matrix (Fin m) (Fin m) R}
    (hg : g ∈ T.points R) :
    g = combinedParamPoint T T₁ e (fun i => aeval (entries g) (combinedCharacters T T₁ e i)) (fun j => aeval (entries g) (complementCoord T T₁ j)) := by
  have h1 : sectionAdjugateMul T g ∈ T₁.points R := (hsub R _).2 (sectionAdjugateMul_mem_points T hg)
  conv_lhs => rw [eq_sectionMatrix_mul_sectionAdjugateMul T g, eq_matrix_map_aeval_coordinates_of_mem_points T₁ h1]
  rw [combinedParamPoint]
  simp only [combinedCharacters, Fin.cons_zero, Fin.cons_succ]
  congr 3
  congr 1
  funext i
  refine Fin.addCases (fun l => ?_) (fun j => ?_) i
  · rw [Fin.append_left, aeval_shiftedSubTowerCoord, aeval_subTowerCoord]; ring
  · rw [Fin.append_right, aeval_complementCoord]

end

end Desingularization.SemistableReduction.AdditivePolynomials.CharacterSplitting
