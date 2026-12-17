import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.SplittingSubgroup
open MvPolynomial Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.CharacteristicSplitting

section
variable {κ : Type u} [Field κ] {m : ℕ}

noncomputable def fieldValuation {R : Type u} [CommRing R] [Algebra κ R] (g g' : Matrix (Fin m) (Fin m) R)
    (P : MvPolynomial (Fin m × Fin m) κ) : R :=
  aeval (entry (g * g')) P - aeval (entry g) P - aeval (entry g') P

theorem value_map {B R : Type u} [CommRing B] [Algebra κ B] [CommRing R] [Algebra κ R]
    (φ : B →ₐ[κ] R) (g g' : Matrix (Fin m) (Fin m) B) (P : MvPolynomial (Fin m × Fin m) κ) :
    φ (fieldValuation g g' P) = fieldValuation (g.map φ) (g'.map φ) P := by
  simp only [fieldValuation, map_sub, ← eval_map, Matrix.map_mul]

theorem value_one {R : Type u} [CommRing R] [Algebra κ R] (P : MvPolynomial (Fin m × Fin m) κ)
    (h : aeval (entry (1 : Matrix (Fin m) (Fin m) R)) P = 0) : fieldValuation (1 : Matrix (Fin m) (Fin m) R) 1 P = 0 := by
  simp [fieldValuation, h]

theorem constantCoeff_eq_aeval {σ : Type} (P : MvPolynomial σ κ) :
    constantCoeff P = aeval (0 : σ → κ) P := by
  have h : eval (0 : σ → κ) P = constantCoeff P := by rw [eval_zero]
  rw [← h, ← coe_aeval_eq_eval]; rfl

variable {p : ℕ} {n : ℕ} (T : Tower κ m (1 + n)) {r e' : ℕ} (T₁ : Tower κ m (r + e'))
  (hsub : ∀ (R : Type u) [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R),
    g ∈ T₁.image R ↔ g ∈ T.image R ∧ aeval (entry g) (T.ξ (initialBasisVector n)) = 0)
  (hch : ∀ l, T₁.IsCharacteristic (T₁.ξ (Fin.castAdd e' l)))
  (c : MvPolynomial (Fin m × Fin m) κ) (hc : T.IsCharacteristic c) (d : Fin r → ℕ) (α : Fin r → ℕ → κ)
  (hc1 : ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ T₁.image R,
    aeval (entry g) c = addOne p d α fun l => aeval (entry g) (T₁.ξ (Fin.castAdd e' l)))

noncomputable def primeComponent (l : Fin r) : MvPolynomial (Fin m × Fin m) κ :=
  aeval (entry (splittingSubgroup T)) (T₁.ξ (Fin.castAdd e' l))

theorem eval_Y_pow {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) (l : Fin r) :
    aeval (entry g) (primeComponent T T₁ l) = aeval (entry (splittingMap T g)) (T₁.ξ (Fin.castAdd e' l)) := eval_firstPolynomial T g _

include hsub hc hc1 in
theorem sigma_add {R : Type u} [CommRing R] [Algebra κ R] {g : Matrix (Fin m) (Fin m) R} (hg : g ∈ T.image R) :
    aeval (entry g) c = Polynomial.aeval (aeval (entry g) (T.ξ (initialBasisVector n))) (primeCoefficient T c) +
      addOne p d α (fun l => aeval (entry g) (primeComponent T T₁ l)) := by
  have hm := firstGenerator_mem T hg
  have h1 : splittingMap T g ∈ T₁.image R := (hsub R _).2 hm
  conv_lhs => rw [eq_sigma_firstGenerator T g]
  rw [hc R _ (sigma_mem T _) _ hm.1, sigma_const, hc1 R _ h1]
  simp only [eval_Y_pow]

include hsub hc hc1 in
theorem signatureSet_mul (hp : p.Prime) [CharP κ p] {R : Type u} [CommRing R] [Algebra κ R]
    {g g' : Matrix (Fin m) (Fin m) R} (hg : g ∈ T.image R) (hg' : g' ∈ T.image R) :
    addOne p d α (fun l => fieldValuation g g' (primeComponent T T₁ l)) =
      Polynomial.aeval (aeval (entry g) (T.ξ (initialBasisVector n))) (primeCoefficient T c) +
        Polynomial.aeval (aeval (entry g') (T.ξ (initialBasisVector n))) (primeCoefficient T c) -
        Polynomial.aeval (aeval (entry g) (T.ξ (initialBasisVector n)) + aeval (entry g') (T.ξ (initialBasisVector n))) (primeCoefficient T c) := by
  have hf : (fun l => fieldValuation g g' (primeComponent T T₁ l)) = (fun l => aeval (entry (g * g')) (primeComponent T T₁ l)) -
      (fun l => aeval (entry g) (primeComponent T T₁ l)) - (fun l => aeval (entry g') (primeComponent T T₁ l)) := rfl
  rw [hf, addOne_sub hp, addOne_sub hp]
  have a1 := sigma_add T T₁ hsub c hc d α hc1 (mul_mem T hg hg')
  have a2 := sigma_add T T₁ hsub c hc d α hc1 hg
  have a3 := sigma_add T T₁ hsub c hc d α hc1 hg'
  have a4 := hc R g hg g' hg'
  rw [firstCoord_add T hg hg'] at a1
  linear_combination a2 + a3 + a4 - a1

end


section
variable {κ : Type u} [Field κ] {m : ℕ}
variable {p : ℕ} {n : ℕ} (T : Tower κ m (1 + n)) {r e' : ℕ} (T₁ : Tower κ m (r + e'))
  (hsub : ∀ (R : Type u) [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R),
    g ∈ T₁.image R ↔ g ∈ T.image R ∧ aeval (entry g) (T.ξ (initialBasisVector n)) = 0)
  (hch : ∀ l, T₁.IsCharacteristic (T₁.ξ (Fin.castAdd e' l)))
  (c : MvPolynomial (Fin m × Fin m) κ) (hc : T.IsCharacteristic c) (d : Fin r → ℕ) (α : Fin r → ℕ → κ)
  (hc1 : ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ T₁.image R,
    aeval (entry g) c = addOne p d α fun l => aeval (entry g) (T₁.ξ (Fin.castAdd e' l)))

include hsub hc hc1 in
theorem sigma_pow_charP (hp : p.Prime) [CharP κ p] (hPA : IsAnisotropicPolynomial.{u} p) (han : IsAnisotropic p d α) (l : Fin r) :
    fieldValuation (T.S.map (aeval fun i => (X (Sum.inl i) : MvPolynomial (Fin (1 + n) ⊕ Fin (1 + n)) κ)))
      (T.S.map (aeval fun i => (X (Sum.inr i) : MvPolynomial (Fin (1 + n) ⊕ Fin (1 + n)) κ)))
      (primeComponent T T₁ l) =
    fieldValuation (splittingSection T (X (Sum.inl (initialBasisVector n)) : MvPolynomial (Fin (1 + n) ⊕ Fin (1 + n)) κ))
      (splittingSection T (X (Sum.inr (initialBasisVector n)) : MvPolynomial (Fin (1 + n) ⊕ Fin (1 + n)) κ)) (primeComponent T T₁ l) := by
  have hD := hPA κ r d α han (Fin (1 + n) ⊕ Fin (1 + n))
    (fun l => fieldValuation (T.S.map (aeval fun i => (X (Sum.inl i) : MvPolynomial (Fin (1 + n) ⊕ Fin (1 + n)) κ)))
      (T.S.map (aeval fun i => (X (Sum.inr i) : MvPolynomial (Fin (1 + n) ⊕ Fin (1 + n)) κ)))
      (primeComponent T T₁ l) -
    fieldValuation (splittingSection T (X (Sum.inl (initialBasisVector n)) : MvPolynomial (Fin (1 + n) ⊕ Fin (1 + n)) κ))
      (splittingSection T (X (Sum.inr (initialBasisVector n)) : MvPolynomial (Fin (1 + n) ⊕ Fin (1 + n)) κ)) (primeComponent T T₁ l)) ?_ ?_
  · exact sub_eq_zero.mp (congrFun hD l)
  · rw [show ∀ (a b : Fin r → MvPolynomial (Fin (1 + n) ⊕ Fin (1 + n)) κ),
        (fun l => a l - b l) = a - b from fun _ _ => rfl, addOne_sub hp,
      signatureSet_mul T T₁ hsub c hc d α hc1 hp (set_mem T _) (set_mem T _),
      signatureSet_mul T T₁ hsub c hc d α hc1 hp (sigma_mem T _) (sigma_mem T _)]
    simp only [coord_set, firstCoord_sigma, sub_self]
  · intro l
    rw [constantCoeff_eq_aeval, map_sub, value_map, value_map, map_aeval_map, map_aeval_map, sigma_map,
      sigma_map]
    simp only [aeval_X, Pi.zero_apply]
    rw [sigma_zero, show (aeval fun _ : Fin (1 + n) => (0 : κ)) = aeval (0 : Fin (1 + n) → κ) from rfl,
      set_zero T κ, sub_self]

include hsub hc hc1 in
theorem firstCoord_mul (hp : p.Prime) [CharP κ p] (hPA : IsAnisotropicPolynomial.{u} p) (han : IsAnisotropic p d α) {R : Type u}
    [CommRing R] [Algebra κ R] {g g' : Matrix (Fin m) (Fin m) R} (hg : g ∈ T.image R)
    (hg' : g' ∈ T.image R) (l : Fin r) :
    fieldValuation g g' (primeComponent T T₁ l) = fieldValuation (splittingSection T (aeval (entry g) (T.ξ (initialBasisVector n)))) (splittingSection T (aeval (entry g') (T.ξ (initialBasisVector n))))
      (primeComponent T T₁ l) := by
  have h := congrArg (aeval (Sum.elim (fun i => aeval (entry g) (T.ξ i)) (fun i => aeval (entry g') (T.ξ i))))
    (sigma_pow_charP T T₁ hsub c hc d α hc1 hp hPA han l)
  rw [value_map, value_map, map_aeval_map, map_aeval_map, sigma_map, sigma_map] at h
  simp only [aeval_X, Sum.elim_inl, Sum.elim_inr] at h
  rw [← eq_set T hg, ← eq_set T hg'] at h
  exact h

include hsub hch hc hc1 in
theorem firstCoord_pow_charP (hp : p.Prime) [CharP κ p] (hCL : lowerCocycle.{u} p) (han : IsAnisotropic p d α) :
    ∃ e : Fin r → Polynomial κ, (∀ l, (e l).coeff 0 = 0) ∧ ∀ l,
      fieldValuation (splittingSection T (X 0 : MvPolynomial (Fin 2) κ)) (splittingSection T (X 1 : MvPolynomial (Fin 2) κ)) (primeComponent T T₁ l) =
        Polynomial.aeval (X 0 + X 1 : MvPolynomial (Fin 2) κ) (e l) -
          Polynomial.aeval (X 0 : MvPolynomial (Fin 2) κ) (e l) -
          Polynomial.aeval (X 1 : MvPolynomial (Fin 2) κ) (e l) := by
  have h1 : addOne p d α (fun l => fieldValuation (splittingSection T (X 0 : MvPolynomial (Fin 2) κ))
      (splittingSection T (X 1 : MvPolynomial (Fin 2) κ)) (primeComponent T T₁ l)) =
      Polynomial.aeval (X 0 + X 1 : MvPolynomial (Fin 2) κ) (-primeCoefficient T c) -
        Polynomial.aeval (X 0 : MvPolynomial (Fin 2) κ) (-primeCoefficient T c) -
        Polynomial.aeval (X 1 : MvPolynomial (Fin 2) κ) (-primeCoefficient T c) := by
    rw [signatureSet_mul T T₁ hsub c hc d α hc1 hp (sigma_mem T _) (sigma_mem T _), firstCoord_sigma, firstCoord_sigma]
    simp only [map_neg]; ring
  have h2 : ∀ l, constantCoeff (fieldValuation (splittingSection T (X 0 : MvPolynomial (Fin 2) κ))
      (splittingSection T (X 1 : MvPolynomial (Fin 2) κ)) (primeComponent T T₁ l)) = 0 := by
    intro l
    rw [constantCoeff_eq_aeval, value_map, sigma_map, sigma_map]
    simp only [aeval_X, Pi.zero_apply]
    rw [sigma_zero]
    apply value_one
    rw [eval_Y_pow, firstGenerator_of_firstCoord_eq_zero T (charpoly_one T (firstCoord_charP T) κ)]
    exact charpoly_one T₁ (hch l) κ
  exact hCL κ r d α han _ (-primeCoefficient T c) h1 h2

end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.CharacteristicSplitting
