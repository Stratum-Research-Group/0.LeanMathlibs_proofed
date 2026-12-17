import Desingularization.SemistableReduction.AdditivePolynomials.MultiplicativeDefect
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
  (e : Fin r → Polynomial κ)
  (he : ∀ l, mulDefect (sectionMatrix T (X 0 : MvPolynomial (Fin 2) κ)) (sectionMatrix T (X 1 : MvPolynomial (Fin 2) κ)) (subTowerCoord T T₁ l) =
        Polynomial.aeval (X 0 + X 1 : MvPolynomial (Fin 2) κ) (e l) -
          Polynomial.aeval (X 0 : MvPolynomial (Fin 2) κ) (e l) -
          Polynomial.aeval (X 1 : MvPolynomial (Fin 2) κ) (e l))

include hsub hc hc1 hp hPA han he in
theorem mulDefect_eq_coboundary {R : Type u} [CommRing R] [Algebra κ R] {g g' : Matrix (Fin m) (Fin m) R}
    (hg : g ∈ T.points R) (hg' : g' ∈ T.points R) (l : Fin r) :
    mulDefect g g' (subTowerCoord T T₁ l) =
      Polynomial.aeval (aeval (entries g) (T.ξ (firstIndex n)) + aeval (entries g') (T.ξ (firstIndex n))) (e l) -
        Polynomial.aeval (aeval (entries g) (T.ξ (firstIndex n))) (e l) -
        Polynomial.aeval (aeval (entries g') (T.ξ (firstIndex n))) (e l) := by
  rw [mulDefect_eq_mulDefect_sectionMatrix T T₁ hsub c hc d α hc1 hp hPA han hg hg' l]
  have h := congrArg (MvPolynomial.aeval ![aeval (entries g) (T.ξ (firstIndex n)), aeval (entries g') (T.ξ (firstIndex n))])
    (he l)
  rw [map_mulDefect, sectionMatrix_map, sectionMatrix_map, map_sub, map_sub, ← Polynomial.aeval_algHom_apply,
    ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply] at h
  simp only [map_add, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h
  exact h

noncomputable def shiftedSubTowerCoord (l : Fin r) : MvPolynomial (Fin m × Fin m) κ :=
  subTowerCoord T T₁ l - Polynomial.aeval (T.ξ (firstIndex n)) (e l)

theorem aeval_shiftedSubTowerCoord {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) (l : Fin r) :
    aeval (entries g) (shiftedSubTowerCoord T T₁ e l) =
      aeval (entries g) (subTowerCoord T T₁ l) - Polynomial.aeval (aeval (entries g) (T.ξ (firstIndex n))) (e l) := by
  rw [shiftedSubTowerCoord, map_sub, ← Polynomial.aeval_algHom_apply]

include hsub hc hc1 hp hPA han he in
theorem isCharacter_shiftedSubTowerCoord (l : Fin r) : T.IsCharacter (shiftedSubTowerCoord T T₁ e l) := by
  intro R _ _ g hg g' hg'
  rw [aeval_shiftedSubTowerCoord, aeval_shiftedSubTowerCoord, aeval_shiftedSubTowerCoord, firstCoordinate_mul_eq_add T hg hg']
  have := mulDefect_eq_coboundary T T₁ hsub c hc d α hc1 hp hPA han e he hg hg' l
  unfold mulDefect at this
  linear_combination this

noncomputable def shiftedCharOnSection : Polynomial κ :=
  charOnSection T c + ∑ l, ∑ i ∈ Finset.range (d l + 1), Polynomial.C (α l i) * (e l) ^ p ^ i

theorem aeval_shiftedCharOnSection {R : Type u} [CommRing R] [Algebra κ R] (t : R) :
    Polynomial.aeval t (shiftedCharOnSection T c d α (p := p) e) =
      Polynomial.aeval t (charOnSection T c) + additivePolyEval p d α (fun l => Polynomial.aeval t (e l)) := by
  simp only [shiftedCharOnSection, additivePolyEval, map_add, map_sum, map_mul, map_pow, Polynomial.aeval_C]

include hsub hc hc1 hp in
theorem aeval_eq_shiftedCharOnSection_add_additivePolyEval {R : Type u} [CommRing R] [Algebra κ R] {g : Matrix (Fin m) (Fin m) R}
    (hg : g ∈ T.points R) :
    aeval (entries g) c = Polynomial.aeval (aeval (entries g) (T.ξ (firstIndex n))) (shiftedCharOnSection T c d α (p := p) e) +
      additivePolyEval p d α (fun l => aeval (entries g) (shiftedSubTowerCoord T T₁ e l)) := by
  have h2 : (fun l => aeval (entries g) (subTowerCoord T T₁ l)) = (fun l => aeval (entries g) (shiftedSubTowerCoord T T₁ e l)) +
      (fun l => Polynomial.aeval (aeval (entries g) (T.ξ (firstIndex n))) (e l)) := by
    funext l; simp [aeval_shiftedSubTowerCoord]
  rw [aeval_eq_charOnSection_add_additivePolyEval T T₁ hsub c hc d α hc1 hg, h2, additivePolyEval_add hp, aeval_shiftedCharOnSection]
  ring

include hsub hc hc1 hp hPA han he in
theorem aeval_add_shiftedCharOnSection : Polynomial.aeval (X 0 + X 1 : MvPolynomial (Fin 2) κ) (shiftedCharOnSection T c d α (p := p) e) =
    Polynomial.aeval (X 0 : MvPolynomial (Fin 2) κ) (shiftedCharOnSection T c d α (p := p) e) +
      Polynomial.aeval (X 1 : MvPolynomial (Fin 2) κ) (shiftedCharOnSection T c d α (p := p) e) := by
  have hA := sectionMatrix_mem_points T (X 0 : MvPolynomial (Fin 2) κ)
  have hB := sectionMatrix_mem_points T (X 1 : MvPolynomial (Fin 2) κ)
  have a1 := aeval_eq_shiftedCharOnSection_add_additivePolyEval T T₁ hsub c hc d α hc1 hp e (mul_mem_points T hA hB)
  have a2 := aeval_eq_shiftedCharOnSection_add_additivePolyEval T T₁ hsub c hc d α hc1 hp e hA
  have a3 := aeval_eq_shiftedCharOnSection_add_additivePolyEval T T₁ hsub c hc d α hc1 hp e hB
  have a4 := hc _ _ hA _ hB
  have a5 : additivePolyEval p d α (fun l => aeval (entries (sectionMatrix T (X 0 : MvPolynomial (Fin 2) κ) *
      sectionMatrix T (X 1 : MvPolynomial (Fin 2) κ))) (shiftedSubTowerCoord T T₁ e l)) =
      additivePolyEval p d α (fun l => aeval (entries (sectionMatrix T (X 0 : MvPolynomial (Fin 2) κ))) (shiftedSubTowerCoord T T₁ e l)) +
      additivePolyEval p d α (fun l => aeval (entries (sectionMatrix T (X 1 : MvPolynomial (Fin 2) κ))) (shiftedSubTowerCoord T T₁ e l)) := by
    rw [← additivePolyEval_add hp]
    congr 1
    funext l
    exact isCharacter_shiftedSubTowerCoord T T₁ hsub c hc d α hc1 hp hPA han e he l _ _ hA _ hB
  rw [firstCoordinate_mul_eq_add T hA hB, firstCoordinate_sectionMatrix, firstCoordinate_sectionMatrix] at a1
  rw [firstCoordinate_sectionMatrix] at a2 a3
  linear_combination a2 + a3 + a4 - a1 - a5

end

end Desingularization.SemistableReduction.AdditivePolynomials.CharacterSplitting
