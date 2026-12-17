import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.SplittingCoordinateArithmetic
open MvPolynomial Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.CharacteristicSplitting

section
variable {κ : Type u} [Field κ] {m : ℕ}
variable {p : ℕ} {n : ℕ} (T : Tower κ m (1 + n)) {r e' : ℕ} (T₁ : Tower κ m (r + e'))
  (hsub : ∀ (R : Type u) [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R),
    g ∈ T₁.image R ↔ g ∈ T.image R ∧ aeval (entry g) (T.ξ (initialBasisVector n)) = 0)
  (c : MvPolynomial (Fin m × Fin m) κ) (hc : T.IsCharacteristic c) (d : Fin r → ℕ) (α : Fin r → ℕ → κ)
  (hc1 : ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ T₁.image R,
    aeval (entry g) c = addOne p d α fun l => aeval (entry g) (T₁.ξ (Fin.castAdd e' l)))
  (hp : p.Prime) [CharP κ p] (hPA : IsAnisotropicPolynomial.{u} p) (han : IsAnisotropic p d α)
  (e : Fin r → Polynomial κ)
  (he : ∀ l, fieldValuation (splittingSection T (X 0 : MvPolynomial (Fin 2) κ)) (splittingSection T (X 1 : MvPolynomial (Fin 2) κ)) (primeComponent T T₁ l) =
        Polynomial.aeval (X 0 + X 1 : MvPolynomial (Fin 2) κ) (e l) -
          Polynomial.aeval (X 0 : MvPolynomial (Fin 2) κ) (e l) -
          Polynomial.aeval (X 1 : MvPolynomial (Fin 2) κ) (e l))

include hsub hc hc1 hp hPA han he in
theorem eval_sigma {R : Type u} [CommRing R] [Algebra κ R] {g g' : Matrix (Fin m) (Fin m) R}
    (hg : g ∈ T.image R) (hg' : g' ∈ T.image R) (l : Fin r) :
    fieldValuation g g' (primeComponent T T₁ l) =
      Polynomial.aeval (aeval (entry g) (T.ξ (initialBasisVector n)) + aeval (entry g') (T.ξ (initialBasisVector n))) (e l) -
        Polynomial.aeval (aeval (entry g) (T.ξ (initialBasisVector n))) (e l) -
        Polynomial.aeval (aeval (entry g') (T.ξ (initialBasisVector n))) (e l) := by
  rw [firstCoord_mul T T₁ hsub c hc d α hc1 hp hPA han hg hg' l]
  have h := congrArg (MvPolynomial.aeval ![aeval (entry g) (T.ξ (initialBasisVector n)), aeval (entry g') (T.ξ (initialBasisVector n))])
    (he l)
  rw [value_map, sigma_map, sigma_map, map_sub, map_sub, ← Polynomial.aeval_algHom_apply,
    ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply] at h
  simp only [map_add, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h
  exact h

noncomputable def quotientComponent (l : Fin r) : MvPolynomial (Fin m × Fin m) κ :=
  primeComponent T T₁ l - Polynomial.aeval (T.ξ (initialBasisVector n)) (e l)

theorem eval_Y_pow_card {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) (l : Fin r) :
    aeval (entry g) (quotientComponent T T₁ e l) =
      aeval (entry g) (primeComponent T T₁ l) - Polynomial.aeval (aeval (entry g) (T.ξ (initialBasisVector n))) (e l) := by
  rw [quotientComponent, map_sub, ← Polynomial.aeval_algHom_apply]

include hsub hc hc1 hp hPA han he in
theorem eval_firstCoord (l : Fin r) : T.IsCharacteristic (quotientComponent T T₁ e l) := by
  intro R _ _ g hg g' hg'
  rw [eval_Y_pow_card, eval_Y_pow_card, eval_Y_pow_card, firstCoord_add T hg hg']
  have := eval_sigma T T₁ hsub c hc d α hc1 hp hPA han e he hg hg' l
  unfold fieldValuation at this
  linear_combination this

noncomputable def quotientCoefficient : Polynomial κ :=
  primeCoefficient T c + ∑ l, ∑ i ∈ Finset.range (d l + 1), Polynomial.C (α l i) * (e l) ^ p ^ i

theorem aeval_gamma {R : Type u} [CommRing R] [Algebra κ R] (t : R) :
    Polynomial.aeval t (quotientCoefficient T c d α (p := p) e) =
      Polynomial.aeval t (primeCoefficient T c) + addOne p d α (fun l => Polynomial.aeval t (e l)) := by
  simp only [quotientCoefficient, addOne, map_add, map_sum, map_mul, map_pow, Polynomial.aeval_C]

include hsub hc hc1 hp in
theorem aeval_sigma {R : Type u} [CommRing R] [Algebra κ R] {g : Matrix (Fin m) (Fin m) R}
    (hg : g ∈ T.image R) :
    aeval (entry g) c = Polynomial.aeval (aeval (entry g) (T.ξ (initialBasisVector n))) (quotientCoefficient T c d α (p := p) e) +
      addOne p d α (fun l => aeval (entry g) (quotientComponent T T₁ e l)) := by
  have h2 : (fun l => aeval (entry g) (primeComponent T T₁ l)) = (fun l => aeval (entry g) (quotientComponent T T₁ e l)) +
      (fun l => Polynomial.aeval (aeval (entry g) (T.ξ (initialBasisVector n))) (e l)) := by
    funext l; simp [eval_Y_pow_card]
  rw [sigma_add T T₁ hsub c hc d α hc1 hg, h2, addOne_add hp, aeval_gamma]
  ring

include hsub hc hc1 hp hPA han he in
theorem aeval_firstCoord : Polynomial.aeval (X 0 + X 1 : MvPolynomial (Fin 2) κ) (quotientCoefficient T c d α (p := p) e) =
    Polynomial.aeval (X 0 : MvPolynomial (Fin 2) κ) (quotientCoefficient T c d α (p := p) e) +
      Polynomial.aeval (X 1 : MvPolynomial (Fin 2) κ) (quotientCoefficient T c d α (p := p) e) := by
  have hA := sigma_mem T (X 0 : MvPolynomial (Fin 2) κ)
  have hB := sigma_mem T (X 1 : MvPolynomial (Fin 2) κ)
  have a1 := aeval_sigma T T₁ hsub c hc d α hc1 hp e (mul_mem T hA hB)
  have a2 := aeval_sigma T T₁ hsub c hc d α hc1 hp e hA
  have a3 := aeval_sigma T T₁ hsub c hc d α hc1 hp e hB
  have a4 := hc _ _ hA _ hB
  have a5 : addOne p d α (fun l => aeval (entry (splittingSection T (X 0 : MvPolynomial (Fin 2) κ) *
      splittingSection T (X 1 : MvPolynomial (Fin 2) κ))) (quotientComponent T T₁ e l)) =
      addOne p d α (fun l => aeval (entry (splittingSection T (X 0 : MvPolynomial (Fin 2) κ))) (quotientComponent T T₁ e l)) +
      addOne p d α (fun l => aeval (entry (splittingSection T (X 1 : MvPolynomial (Fin 2) κ))) (quotientComponent T T₁ e l)) := by
    rw [← addOne_add hp]
    congr 1
    funext l
    exact eval_firstCoord T T₁ hsub c hc d α hc1 hp hPA han e he l _ _ hA _ hB
  rw [firstCoord_add T hA hB, firstCoord_sigma, firstCoord_sigma] at a1
  rw [firstCoord_sigma] at a2 a3
  linear_combination a2 + a3 + a4 - a1 - a5

end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.CharacteristicSplitting
