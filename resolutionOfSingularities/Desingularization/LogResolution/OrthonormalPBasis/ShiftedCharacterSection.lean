import Desingularization.LogResolution.OrthonormalPBasis.MultiplicativityDefect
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
  (e : Fin r → Polynomial κ)
  (he : ∀ l, multiplicativityDefect (sectionMatrix T (X 0 : MvPolynomial (Fin 2) κ)) (sectionMatrix T (X 1 : MvPolynomial (Fin 2) κ)) (subTowerCoordinates T T₁ l) =
        Polynomial.aeval (X 0 + X 1 : MvPolynomial (Fin 2) κ) (e l) -
          Polynomial.aeval (X 0 : MvPolynomial (Fin 2) κ) (e l) -
          Polynomial.aeval (X 1 : MvPolynomial (Fin 2) κ) (e l))

include hsub hc hc1 hp hPA han he in
theorem multiplicativityDefect_subTowerCoordinates_of_mem_points {R : Type u} [CommRing R] [Algebra κ R] {g g' : Matrix (Fin m) (Fin m) R}
    (hg : g ∈ T.points R) (hg' : g' ∈ T.points R) (l : Fin r) :
    multiplicativityDefect g g' (subTowerCoordinates T T₁ l) =
      Polynomial.aeval (aeval (entries g) (T.ξ (firstIndex n)) + aeval (entries g') (T.ξ (firstIndex n))) (e l) -
        Polynomial.aeval (aeval (entries g) (T.ξ (firstIndex n))) (e l) -
        Polynomial.aeval (aeval (entries g') (T.ξ (firstIndex n))) (e l) := by
  rw [multiplicativityDefect_eq_sectionMatrix T T₁ hsub c hc d α hc1 hp hPA han hg hg' l]
  have h := congrArg (MvPolynomial.aeval ![aeval (entries g) (T.ξ (firstIndex n)), aeval (entries g') (T.ξ (firstIndex n))])
    (he l)
  rw [map_multiplicativityDefect, sectionMatrix_map, sectionMatrix_map, map_sub, map_sub, ← Polynomial.aeval_algHom_apply,
    ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply] at h
  simp only [map_add, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h
  exact h

noncomputable def shiftedSubTowerCoordinates (l : Fin r) : MvPolynomial (Fin m × Fin m) κ :=
  subTowerCoordinates T T₁ l - Polynomial.aeval (T.ξ (firstIndex n)) (e l)

theorem aeval_entries_shiftedSubTowerCoordinates {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) (l : Fin r) :
    aeval (entries g) (shiftedSubTowerCoordinates T T₁ e l) =
      aeval (entries g) (subTowerCoordinates T T₁ l) - Polynomial.aeval (aeval (entries g) (T.ξ (firstIndex n))) (e l) := by
  rw [shiftedSubTowerCoordinates, map_sub, ← Polynomial.aeval_algHom_apply]

include hsub hc hc1 hp hPA han he in
theorem isCharacter_shiftedSubTowerCoordinates (l : Fin r) : T.IsCharacter (shiftedSubTowerCoordinates T T₁ e l) := by
  intro R _ _ g hg g' hg'
  rw [aeval_entries_shiftedSubTowerCoordinates, aeval_entries_shiftedSubTowerCoordinates, aeval_entries_shiftedSubTowerCoordinates, coord_firstIndex_mul T hg hg']
  have := multiplicativityDefect_subTowerCoordinates_of_mem_points T T₁ hsub c hc d α hc1 hp hPA han e he hg hg' l
  unfold multiplicativityDefect at this
  linear_combination this

noncomputable def shiftedCharOnSection : Polynomial κ :=
  charOnSection T c + ∑ l, ∑ i ∈ Finset.range (d l + 1), Polynomial.C (α l i) * (e l) ^ p ^ i

theorem aeval_shiftedCharOnSection {R : Type u} [CommRing R] [Algebra κ R] (t : R) :
    Polynomial.aeval t (shiftedCharOnSection T c d α (p := p) e) =
      Polynomial.aeval t (charOnSection T c) + evalAdditivePolynomial p d α (fun l => Polynomial.aeval t (e l)) := by
  simp only [shiftedCharOnSection, evalAdditivePolynomial, map_add, map_sum, map_mul, map_pow, Polynomial.aeval_C]

include hsub hc hc1 hp in
theorem aeval_entries_eq_shiftedCharOnSection_add {R : Type u} [CommRing R] [Algebra κ R] {g : Matrix (Fin m) (Fin m) R}
    (hg : g ∈ T.points R) :
    aeval (entries g) c = Polynomial.aeval (aeval (entries g) (T.ξ (firstIndex n))) (shiftedCharOnSection T c d α (p := p) e) +
      evalAdditivePolynomial p d α (fun l => aeval (entries g) (shiftedSubTowerCoordinates T T₁ e l)) := by
  have h2 : (fun l => aeval (entries g) (subTowerCoordinates T T₁ l)) = (fun l => aeval (entries g) (shiftedSubTowerCoordinates T T₁ e l)) +
      (fun l => Polynomial.aeval (aeval (entries g) (T.ξ (firstIndex n))) (e l)) := by
    funext l; simp [aeval_entries_shiftedSubTowerCoordinates]
  rw [aeval_entries_eq_charOnSection_add_evalAdditivePolynomial T T₁ hsub c hc d α hc1 hg, h2, evalAdditivePolynomial_add hp, aeval_shiftedCharOnSection]
  ring

include hsub hc hc1 hp hPA han he in
theorem aeval_add_shiftedCharOnSection : Polynomial.aeval (X 0 + X 1 : MvPolynomial (Fin 2) κ) (shiftedCharOnSection T c d α (p := p) e) =
    Polynomial.aeval (X 0 : MvPolynomial (Fin 2) κ) (shiftedCharOnSection T c d α (p := p) e) +
      Polynomial.aeval (X 1 : MvPolynomial (Fin 2) κ) (shiftedCharOnSection T c d α (p := p) e) := by
  have hA := sectionMatrix_mem_points T (X 0 : MvPolynomial (Fin 2) κ)
  have hB := sectionMatrix_mem_points T (X 1 : MvPolynomial (Fin 2) κ)
  have a1 := aeval_entries_eq_shiftedCharOnSection_add T T₁ hsub c hc d α hc1 hp e (mul_mem T hA hB)
  have a2 := aeval_entries_eq_shiftedCharOnSection_add T T₁ hsub c hc d α hc1 hp e hA
  have a3 := aeval_entries_eq_shiftedCharOnSection_add T T₁ hsub c hc d α hc1 hp e hB
  have a4 := hc _ _ hA _ hB
  have a5 : evalAdditivePolynomial p d α (fun l => aeval (entries (sectionMatrix T (X 0 : MvPolynomial (Fin 2) κ) *
      sectionMatrix T (X 1 : MvPolynomial (Fin 2) κ))) (shiftedSubTowerCoordinates T T₁ e l)) =
      evalAdditivePolynomial p d α (fun l => aeval (entries (sectionMatrix T (X 0 : MvPolynomial (Fin 2) κ))) (shiftedSubTowerCoordinates T T₁ e l)) +
      evalAdditivePolynomial p d α (fun l => aeval (entries (sectionMatrix T (X 1 : MvPolynomial (Fin 2) κ))) (shiftedSubTowerCoordinates T T₁ e l)) := by
    rw [← evalAdditivePolynomial_add hp]
    congr 1
    funext l
    exact isCharacter_shiftedSubTowerCoordinates T T₁ hsub c hc d α hc1 hp hPA han e he l _ _ hA _ hB
  rw [coord_firstIndex_mul T hA hB, coord_firstIndex_sectionMatrix, coord_firstIndex_sectionMatrix] at a1
  rw [coord_firstIndex_sectionMatrix] at a2 a3
  linear_combination a2 + a3 + a4 - a1 - a5

end

end Desingularization.LogResolution.AdditivePolynomials.AdditiveSplitting
