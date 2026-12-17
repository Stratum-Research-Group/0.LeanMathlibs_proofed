import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.QuotientComponent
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
  (e : Fin r → Polynomial κ) (he0 : ∀ l, (e l).coeff 0 = 0)
  (he : ∀ l, fieldValuation (splittingSection T (X 0 : MvPolynomial (Fin 2) κ)) (splittingSection T (X 1 : MvPolynomial (Fin 2) κ)) (primeComponent T T₁ l) =
        Polynomial.aeval (X 0 + X 1 : MvPolynomial (Fin 2) κ) (e l) -
          Polynomial.aeval (X 0 : MvPolynomial (Fin 2) κ) (e l) -
          Polynomial.aeval (X 1 : MvPolynomial (Fin 2) κ) (e l))

noncomputable def quotientSubspace : Fin (r + 1) → MvPolynomial (Fin m × Fin m) κ :=
  Fin.cons (T.ξ (initialBasisVector n)) (quotientComponent T T₁ e)

noncomputable def quotientDifferential : Fin (r + 1) → ℕ := Fin.cons (quotientCoefficient T c d α (p := p) e).natDegree d

noncomputable def quotientLeadingCoeff : Fin (r + 1) → ℕ → κ :=
  Fin.cons (fun i => (quotientCoefficient T c d α (p := p) e).coeff (p ^ i)) α

include hsub hc hc1 hp hPA han he in
theorem charP_eq (l : Fin (r + 1)) : T.IsCharacteristic (quotientSubspace T T₁ e l) := by
  refine Fin.cases ?_ (fun l => ?_) l
  · simp only [quotientSubspace, Fin.cons_zero]; exact firstCoord_charP T
  · simp only [quotientSubspace, Fin.cons_succ]; exact eval_firstCoord T T₁ hsub c hc d α hc1 hp hPA han e he l

include hsub hc hc1 hp hPA han he in
theorem map_sigma {R : Type u} [CommRing R] [Algebra κ R] {g : Matrix (Fin m) (Fin m) R}
    (hg : g ∈ T.image R) :
    aeval (entry g) c = addOne p (quotientDifferential T c d α (p := p) e) (quotientLeadingCoeff T c d α (p := p) e)
      (fun l => aeval (entry g) (quotientSubspace T T₁ e l)) := by
  rw [aeval_sigma T T₁ hsub c hc d α hc1 hp e hg,
    additive_form hp _ (aeval_firstCoord T T₁ hsub c hc d α hc1 hp hPA han e he)]
  simp only [addOne, Fin.sum_univ_succ, quotientDifferential, quotientLeadingCoeff, quotientSubspace, Fin.cons_zero, Fin.cons_succ]

theorem eval_zero {R : Type u} [CommRing R] [Algebra κ R] (l : Fin r) (he0 : ∀ l, (e l).coeff 0 = 0) :
    Polynomial.aeval (0 : R) (e l) = 0 := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, he0, map_zero]

noncomputable def quotientComplement (j : Fin e') : MvPolynomial (Fin m × Fin m) κ :=
  aeval (entry (splittingSubgroup T)) (T₁.ξ (Fin.natAdd r j))

theorem eval_W_pow_card {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) (j : Fin e') :
    aeval (entry g) (quotientComplement T T₁ j) = aeval (entry (splittingMap T g)) (T₁.ξ (Fin.natAdd r j)) := eval_firstPolynomial T g _

noncomputable def quotientPoint {R : Type u} [CommRing R] [Algebra κ R] (v : Fin (r + 1) → R) (w : Fin e' → R) :
    Matrix (Fin m) (Fin m) R :=
  splittingSection T (v 0) * T₁.S.map (aeval (Fin.append (fun l => v l.succ + Polynomial.aeval (v 0) (e l)) w))

include hsub in
theorem point_mem {R : Type u} [CommRing R] [Algebra κ R] (v : Fin (r + 1) → R) (w : Fin e' → R) :
    quotientPoint T T₁ e v w ∈ T.image R :=
  mul_mem T (sigma_mem T _) ((hsub R _).1 (set_mem T₁ _)).1

include hsub in
theorem point_coord {R : Type u} [CommRing R] [Algebra κ R] (v : Fin (r + 1) → R) (w : Fin e' → R) :
    (∀ i, aeval (entry (quotientPoint T T₁ e v w)) (quotientSubspace T T₁ e i) = v i) ∧
      ∀ j, aeval (entry (quotientPoint T T₁ e v w)) (quotientComplement T T₁ j) = w j := by
  have hk := (hsub R _).1 (set_mem T₁
    (Fin.append (fun l => v l.succ + Polynomial.aeval (v 0) (e l)) w))
  obtain ⟨h1, h2⟩ := firstGenerator_sigma_mul T (v 0) hk.1 hk.2
  refine ⟨fun i => ?_, fun j => ?_⟩
  · refine Fin.cases ?_ (fun l => ?_) i
    · simp only [quotientSubspace, Fin.cons_zero]; exact h1
    · simp only [quotientSubspace, Fin.cons_succ]
      rw [eval_Y_pow_card, eval_Y_pow, quotientPoint, h1, h2, coord_set, Fin.append_left]
      ring
  · rw [eval_W_pow_card, quotientPoint, h2, coord_set, Fin.append_right]

include hsub in
theorem eq_point {R : Type u} [CommRing R] [Algebra κ R] {g : Matrix (Fin m) (Fin m) R}
    (hg : g ∈ T.image R) :
    g = quotientPoint T T₁ e (fun i => aeval (entry g) (quotientSubspace T T₁ e i)) (fun j => aeval (entry g) (quotientComplement T T₁ j)) := by
  have h1 : splittingMap T g ∈ T₁.image R := (hsub R _).2 (firstGenerator_mem T hg)
  conv_lhs => rw [eq_sigma_firstGenerator T g, eq_set T₁ h1]
  rw [quotientPoint]
  simp only [quotientSubspace, Fin.cons_zero, Fin.cons_succ]
  congr 3
  congr 1
  funext i
  refine Fin.addCases (fun l => ?_) (fun j => ?_) i
  · rw [Fin.append_left, eval_Y_pow_card, eval_Y_pow]; ring
  · rw [Fin.append_right, eval_W_pow_card]

end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.CharacteristicSplitting
