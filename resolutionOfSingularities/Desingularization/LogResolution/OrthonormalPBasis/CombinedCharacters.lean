import Desingularization.LogResolution.OrthonormalPBasis.ShiftedCharacterSection
open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.AdditiveSplitting

section
variable {κ : Type u} [Field κ] {m : ℕ}
variable {p : ℕ} {n : ℕ} (T : UnipotentCoordinateTower κ m (1 + n)) {r e' : ℕ} (T₁ : UnipotentCoordinateTower κ m (r + e'))
  (hsub : ∀ (R : Type u) [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R),
    g ∈ T₁.points R ↔ g ∈ T.points R ∧ aeval (entries g) (T.ξ (firstIndex n)) = 0)
  (c : MvPolynomial (Fin m × Fin m) κ) (hc : T.IsCharacter c) (d : Fin r → ℕ) (α : Fin r → ℕ → κ)
  (hc1 : ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ T₁.points R,
    aeval (entries g) c = evalAdditivePolynomial p d α fun l => aeval (entries g) (T₁.ξ (Fin.castAdd e' l)))
  (hp : p.Prime) [CharP κ p] (hPA : PolyMapToAnisotropicKernelEqZero.{u} p) (han : IsAnisotropicPrincipalPart p d α)
  (e : Fin r → Polynomial κ) (he0 : ∀ l, (e l).coeff 0 = 0)
  (he : ∀ l, multiplicativityDefect (sectionMatrix T (X 0 : MvPolynomial (Fin 2) κ)) (sectionMatrix T (X 1 : MvPolynomial (Fin 2) κ)) (subTowerCoordinates T T₁ l) =
        Polynomial.aeval (X 0 + X 1 : MvPolynomial (Fin 2) κ) (e l) -
          Polynomial.aeval (X 0 : MvPolynomial (Fin 2) κ) (e l) -
          Polynomial.aeval (X 1 : MvPolynomial (Fin 2) κ) (e l))

noncomputable def combinedCharacters : Fin (r + 1) → MvPolynomial (Fin m × Fin m) κ :=
  Fin.cons (T.ξ (firstIndex n)) (shiftedSubTowerCoordinates T T₁ e)

noncomputable def combinedDegrees : Fin (r + 1) → ℕ := Fin.cons (shiftedCharOnSection T c d α (p := p) e).natDegree d

noncomputable def combinedCoeffs : Fin (r + 1) → ℕ → κ :=
  Fin.cons (fun i => (shiftedCharOnSection T c d α (p := p) e).coeff (p ^ i)) α

include hsub hc hc1 hp hPA han he in
theorem isCharacter_combinedCharacters (l : Fin (r + 1)) : T.IsCharacter (combinedCharacters T T₁ e l) := by
  refine Fin.cases ?_ (fun l => ?_) l
  · simp only [combinedCharacters, Fin.cons_zero]; exact isCharacter_coord_firstIndex T
  · simp only [combinedCharacters, Fin.cons_succ]; exact isCharacter_shiftedSubTowerCoordinates T T₁ hsub c hc d α hc1 hp hPA han e he l

include hsub hc hc1 hp hPA han he in
theorem aeval_entries_eq_evalAdditivePolynomial_combinedCharacters {R : Type u} [CommRing R] [Algebra κ R] {g : Matrix (Fin m) (Fin m) R}
    (hg : g ∈ T.points R) :
    aeval (entries g) c = evalAdditivePolynomial p (combinedDegrees T c d α (p := p) e) (combinedCoeffs T c d α (p := p) e)
      (fun l => aeval (entries g) (combinedCharacters T T₁ e l)) := by
  rw [aeval_entries_eq_shiftedCharOnSection_add T T₁ hsub c hc d α hc1 hp e hg,
    aeval_eq_sum_coeff_pow_of_additive hp _ (aeval_add_shiftedCharOnSection T T₁ hsub c hc d α hc1 hp hPA han e he)]
  simp only [evalAdditivePolynomial, Fin.sum_univ_succ, combinedDegrees, combinedCoeffs, combinedCharacters, Fin.cons_zero, Fin.cons_succ]

theorem aeval_zero_eq_zero_of_coeff_zero_eq_zero {R : Type u} [CommRing R] [Algebra κ R] (l : Fin r) (he0 : ∀ l, (e l).coeff 0 = 0) :
    Polynomial.aeval (0 : R) (e l) = 0 := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, he0, map_zero]

noncomputable def subTowerComplementCoordinates (j : Fin e') : MvPolynomial (Fin m × Fin m) κ :=
  aeval (entries (genericNormalizedMatrix T)) (T₁.ξ (Fin.natAdd r j))

theorem aeval_entries_subTowerComplementCoordinates {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) (j : Fin e') :
    aeval (entries g) (subTowerComplementCoordinates T T₁ j) = aeval (entries (normalizedMatrix T g)) (T₁.ξ (Fin.natAdd r j)) := aeval_entries_aeval_genericNormalizedMatrix T g _

noncomputable def combinedPoint {R : Type u} [CommRing R] [Algebra κ R] (v : Fin (r + 1) → R) (w : Fin e' → R) :
    Matrix (Fin m) (Fin m) R :=
  sectionMatrix T (v 0) * T₁.S.map (aeval (Fin.append (fun l => v l.succ + Polynomial.aeval (v 0) (e l)) w))

include hsub in
theorem combinedPoint_mem_points {R : Type u} [CommRing R] [Algebra κ R] (v : Fin (r + 1) → R) (w : Fin e' → R) :
    combinedPoint T T₁ e v w ∈ T.points R :=
  mul_mem T (sectionMatrix_mem_points T _) ((hsub R _).1 (matrix_map_aeval_mem_points T₁ _)).1

include hsub in
theorem aeval_entries_combinedPoint {R : Type u} [CommRing R] [Algebra κ R] (v : Fin (r + 1) → R) (w : Fin e' → R) :
    (∀ i, aeval (entries (combinedPoint T T₁ e v w)) (combinedCharacters T T₁ e i) = v i) ∧
      ∀ j, aeval (entries (combinedPoint T T₁ e v w)) (subTowerComplementCoordinates T T₁ j) = w j := by
  have hk := (hsub R _).1 (matrix_map_aeval_mem_points T₁
    (Fin.append (fun l => v l.succ + Polynomial.aeval (v 0) (e l)) w))
  obtain ⟨h1, h2⟩ := normalizedMatrix_sectionMatrix_mul T (v 0) hk.1 hk.2
  refine ⟨fun i => ?_, fun j => ?_⟩
  · refine Fin.cases ?_ (fun l => ?_) i
    · simp only [combinedCharacters, Fin.cons_zero]; exact h1
    · simp only [combinedCharacters, Fin.cons_succ]
      rw [aeval_entries_shiftedSubTowerCoordinates, aeval_entries_subTowerCoordinates, combinedPoint, h1, h2, aeval_entries_matrix_map_aeval_coord, Fin.append_left]
      ring
  · rw [aeval_entries_subTowerComplementCoordinates, combinedPoint, h2, aeval_entries_matrix_map_aeval_coord, Fin.append_right]

include hsub in
theorem eq_combinedPoint_of_mem_points {R : Type u} [CommRing R] [Algebra κ R] {g : Matrix (Fin m) (Fin m) R}
    (hg : g ∈ T.points R) :
    g = combinedPoint T T₁ e (fun i => aeval (entries g) (combinedCharacters T T₁ e i)) (fun j => aeval (entries g) (subTowerComplementCoordinates T T₁ j)) := by
  have h1 : normalizedMatrix T g ∈ T₁.points R := (hsub R _).2 (normalizedMatrix_mem_points_and_coord_eq_zero T hg)
  conv_lhs => rw [eq_sectionMatrix_mul_normalizedMatrix T g, eq_matrix_map_aeval_coord_of_mem_points T₁ h1]
  rw [combinedPoint]
  simp only [combinedCharacters, Fin.cons_zero, Fin.cons_succ]
  congr 3
  congr 1
  funext i
  refine Fin.addCases (fun l => ?_) (fun j => ?_) i
  · rw [Fin.append_left, aeval_entries_shiftedSubTowerCoordinates, aeval_entries_subTowerCoordinates]; ring
  · rw [Fin.append_right, aeval_entries_subTowerComplementCoordinates]

end

end Desingularization.LogResolution.AdditivePolynomials.AdditiveSplitting
