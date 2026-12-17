import Desingularization.SemistableReduction.AdditivePolynomials.SectionMatrix
open MvPolynomial Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.CharacterSplitting

section
variable {κ : Type u} [Field κ] {m : ℕ}

noncomputable def mulDefect {R : Type u} [CommRing R] [Algebra κ R] (g g' : Matrix (Fin m) (Fin m) R)
    (P : MvPolynomial (Fin m × Fin m) κ) : R :=
  aeval (entries (g * g')) P - aeval (entries g) P - aeval (entries g') P

theorem map_mulDefect {B R : Type u} [CommRing B] [Algebra κ B] [CommRing R] [Algebra κ R]
    (φ : B →ₐ[κ] R) (g g' : Matrix (Fin m) (Fin m) B) (P : MvPolynomial (Fin m × Fin m) κ) :
    φ (mulDefect g g' P) = mulDefect (g.map φ) (g'.map φ) P := by
  simp only [mulDefect, map_sub, ← aeval_entries_map, Matrix.map_mul]

theorem mulDefect_one_one_of_aeval_eq_zero {R : Type u} [CommRing R] [Algebra κ R] (P : MvPolynomial (Fin m × Fin m) κ)
    (h : aeval (entries (1 : Matrix (Fin m) (Fin m) R)) P = 0) : mulDefect (1 : Matrix (Fin m) (Fin m) R) 1 P = 0 := by
  simp [mulDefect, h]

theorem constantCoeff_eq_aeval_zero {σ : Type} (P : MvPolynomial σ κ) :
    constantCoeff P = aeval (0 : σ → κ) P := by
  have h : eval (0 : σ → κ) P = constantCoeff P := by rw [eval_zero]
  rw [← h, ← coe_aeval_eq_eval]; rfl

variable {p : ℕ} {n : ℕ} (T : UnipotentTower κ m (1 + n)) {r e' : ℕ} (T₁ : UnipotentTower κ m (r + e'))
  (hsub : ∀ (R : Type u) [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R),
    g ∈ T₁.points R ↔ g ∈ T.points R ∧ aeval (entries g) (T.ξ (firstIndex n)) = 0)
  (hch : ∀ l, T₁.IsCharacter (T₁.ξ (Fin.castAdd e' l)))
  (c : MvPolynomial (Fin m × Fin m) κ) (hc : T.IsCharacter c) (d : Fin r → ℕ) (α : Fin r → ℕ → κ)
  (hc1 : ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ T₁.points R,
    aeval (entries g) c = additivePolyEval p d α fun l => aeval (entries g) (T₁.ξ (Fin.castAdd e' l)))

noncomputable def subTowerCoord (l : Fin r) : MvPolynomial (Fin m × Fin m) κ :=
  aeval (entries (sectionAdjugateMulGeneric T)) (T₁.ξ (Fin.castAdd e' l))

theorem aeval_subTowerCoord {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) (l : Fin r) :
    aeval (entries g) (subTowerCoord T T₁ l) = aeval (entries (sectionAdjugateMul T g)) (T₁.ξ (Fin.castAdd e' l)) := aeval_aeval_sectionAdjugateMulGeneric T g _

include hsub hc hc1 in
theorem aeval_eq_charOnSection_add_additivePolyEval {R : Type u} [CommRing R] [Algebra κ R] {g : Matrix (Fin m) (Fin m) R} (hg : g ∈ T.points R) :
    aeval (entries g) c = Polynomial.aeval (aeval (entries g) (T.ξ (firstIndex n))) (charOnSection T c) +
      additivePolyEval p d α (fun l => aeval (entries g) (subTowerCoord T T₁ l)) := by
  have hm := sectionAdjugateMul_mem_points T hg
  have h1 : sectionAdjugateMul T g ∈ T₁.points R := (hsub R _).2 hm
  conv_lhs => rw [eq_sectionMatrix_mul_sectionAdjugateMul T g]
  rw [hc R _ (sectionMatrix_mem_points T _) _ hm.1, aeval_sectionMatrix_eq_charOnSection, hc1 R _ h1]
  simp only [aeval_subTowerCoord]

include hsub hc hc1 in
theorem additivePolyEval_mulDefect_eq_coboundary (hp : p.Prime) [CharP κ p] {R : Type u} [CommRing R] [Algebra κ R]
    {g g' : Matrix (Fin m) (Fin m) R} (hg : g ∈ T.points R) (hg' : g' ∈ T.points R) :
    additivePolyEval p d α (fun l => mulDefect g g' (subTowerCoord T T₁ l)) =
      Polynomial.aeval (aeval (entries g) (T.ξ (firstIndex n))) (charOnSection T c) +
        Polynomial.aeval (aeval (entries g') (T.ξ (firstIndex n))) (charOnSection T c) -
        Polynomial.aeval (aeval (entries g) (T.ξ (firstIndex n)) + aeval (entries g') (T.ξ (firstIndex n))) (charOnSection T c) := by
  have hf : (fun l => mulDefect g g' (subTowerCoord T T₁ l)) = (fun l => aeval (entries (g * g')) (subTowerCoord T T₁ l)) -
      (fun l => aeval (entries g) (subTowerCoord T T₁ l)) - (fun l => aeval (entries g') (subTowerCoord T T₁ l)) := rfl
  rw [hf, additivePolyEval_sub hp, additivePolyEval_sub hp]
  have a1 := aeval_eq_charOnSection_add_additivePolyEval T T₁ hsub c hc d α hc1 (mul_mem_points T hg hg')
  have a2 := aeval_eq_charOnSection_add_additivePolyEval T T₁ hsub c hc d α hc1 hg
  have a3 := aeval_eq_charOnSection_add_additivePolyEval T T₁ hsub c hc d α hc1 hg'
  have a4 := hc R g hg g' hg'
  rw [firstCoordinate_mul_eq_add T hg hg'] at a1
  linear_combination a2 + a3 + a4 - a1

end

section
variable {κ : Type u} [Field κ] {m : ℕ}
variable {p : ℕ} {n : ℕ} (T : UnipotentTower κ m (1 + n)) {r e' : ℕ} (T₁ : UnipotentTower κ m (r + e'))
  (hsub : ∀ (R : Type u) [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R),
    g ∈ T₁.points R ↔ g ∈ T.points R ∧ aeval (entries g) (T.ξ (firstIndex n)) = 0)
  (hch : ∀ l, T₁.IsCharacter (T₁.ξ (Fin.castAdd e' l)))
  (c : MvPolynomial (Fin m × Fin m) κ) (hc : T.IsCharacter c) (d : Fin r → ℕ) (α : Fin r → ℕ → κ)
  (hc1 : ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ T₁.points R,
    aeval (entries g) c = additivePolyEval p d α fun l => aeval (entries g) (T₁.ξ (Fin.castAdd e' l)))

include hsub hc hc1 in
theorem mulDefect_generic_eq_mulDefect_sectionMatrix (hp : p.Prime) [CharP κ p] (hPA : PolyMapToAnisotropicKernelConstant.{u} p) (han : IsAnisotropic p d α) (l : Fin r) :
    mulDefect (T.S.map (aeval fun i => (X (Sum.inl i) : MvPolynomial (Fin (1 + n) ⊕ Fin (1 + n)) κ)))
      (T.S.map (aeval fun i => (X (Sum.inr i) : MvPolynomial (Fin (1 + n) ⊕ Fin (1 + n)) κ)))
      (subTowerCoord T T₁ l) =
    mulDefect (sectionMatrix T (X (Sum.inl (firstIndex n)) : MvPolynomial (Fin (1 + n) ⊕ Fin (1 + n)) κ))
      (sectionMatrix T (X (Sum.inr (firstIndex n)) : MvPolynomial (Fin (1 + n) ⊕ Fin (1 + n)) κ)) (subTowerCoord T T₁ l) := by
  have hD := hPA κ r d α han (Fin (1 + n) ⊕ Fin (1 + n))
    (fun l => mulDefect (T.S.map (aeval fun i => (X (Sum.inl i) : MvPolynomial (Fin (1 + n) ⊕ Fin (1 + n)) κ)))
      (T.S.map (aeval fun i => (X (Sum.inr i) : MvPolynomial (Fin (1 + n) ⊕ Fin (1 + n)) κ)))
      (subTowerCoord T T₁ l) -
    mulDefect (sectionMatrix T (X (Sum.inl (firstIndex n)) : MvPolynomial (Fin (1 + n) ⊕ Fin (1 + n)) κ))
      (sectionMatrix T (X (Sum.inr (firstIndex n)) : MvPolynomial (Fin (1 + n) ⊕ Fin (1 + n)) κ)) (subTowerCoord T T₁ l)) ?_ ?_
  · exact sub_eq_zero.mp (congrFun hD l)
  · rw [show ∀ (a b : Fin r → MvPolynomial (Fin (1 + n) ⊕ Fin (1 + n)) κ),
        (fun l => a l - b l) = a - b from fun _ _ => rfl, additivePolyEval_sub hp,
      additivePolyEval_mulDefect_eq_coboundary T T₁ hsub c hc d α hc1 hp (matrix_map_aeval_mem_points T _) (matrix_map_aeval_mem_points T _),
      additivePolyEval_mulDefect_eq_coboundary T T₁ hsub c hc d α hc1 hp (sectionMatrix_mem_points T _) (sectionMatrix_mem_points T _)]
    simp only [aeval_coordinates_matrix_map_aeval, firstCoordinate_sectionMatrix, sub_self]
  · intro l
    rw [constantCoeff_eq_aeval_zero, map_sub, map_mulDefect, map_mulDefect, map_aeval_map_algHom, map_aeval_map_algHom, sectionMatrix_map,
      sectionMatrix_map]
    simp only [aeval_X, Pi.zero_apply]
    rw [sectionMatrix_zero, show (aeval fun _ : Fin (1 + n) => (0 : κ)) = aeval (0 : Fin (1 + n) → κ) from rfl,
      matrix_map_aeval_zero T κ, sub_self]

include hsub hc hc1 in
theorem mulDefect_eq_mulDefect_sectionMatrix (hp : p.Prime) [CharP κ p] (hPA : PolyMapToAnisotropicKernelConstant.{u} p) (han : IsAnisotropic p d α) {R : Type u}
    [CommRing R] [Algebra κ R] {g g' : Matrix (Fin m) (Fin m) R} (hg : g ∈ T.points R)
    (hg' : g' ∈ T.points R) (l : Fin r) :
    mulDefect g g' (subTowerCoord T T₁ l) = mulDefect (sectionMatrix T (aeval (entries g) (T.ξ (firstIndex n)))) (sectionMatrix T (aeval (entries g') (T.ξ (firstIndex n))))
      (subTowerCoord T T₁ l) := by
  have h := congrArg (aeval (Sum.elim (fun i => aeval (entries g) (T.ξ i)) (fun i => aeval (entries g') (T.ξ i))))
    (mulDefect_generic_eq_mulDefect_sectionMatrix T T₁ hsub c hc d α hc1 hp hPA han l)
  rw [map_mulDefect, map_mulDefect, map_aeval_map_algHom, map_aeval_map_algHom, sectionMatrix_map, sectionMatrix_map] at h
  simp only [aeval_X, Sum.elim_inl, Sum.elim_inr] at h
  rw [← eq_matrix_map_aeval_coordinates_of_mem_points T hg, ← eq_matrix_map_aeval_coordinates_of_mem_points T hg'] at h
  exact h

include hsub hch hc hc1 in
theorem exists_mulDefect_sectionMatrix_eq_coboundary (hp : p.Prime) [CharP κ p] (hCL : CocycleIsCoboundaryOfAnisotropic.{u} p) (han : IsAnisotropic p d α) :
    ∃ e : Fin r → Polynomial κ, (∀ l, (e l).coeff 0 = 0) ∧ ∀ l,
      mulDefect (sectionMatrix T (X 0 : MvPolynomial (Fin 2) κ)) (sectionMatrix T (X 1 : MvPolynomial (Fin 2) κ)) (subTowerCoord T T₁ l) =
        Polynomial.aeval (X 0 + X 1 : MvPolynomial (Fin 2) κ) (e l) -
          Polynomial.aeval (X 0 : MvPolynomial (Fin 2) κ) (e l) -
          Polynomial.aeval (X 1 : MvPolynomial (Fin 2) κ) (e l) := by
  have h1 : additivePolyEval p d α (fun l => mulDefect (sectionMatrix T (X 0 : MvPolynomial (Fin 2) κ))
      (sectionMatrix T (X 1 : MvPolynomial (Fin 2) κ)) (subTowerCoord T T₁ l)) =
      Polynomial.aeval (X 0 + X 1 : MvPolynomial (Fin 2) κ) (-charOnSection T c) -
        Polynomial.aeval (X 0 : MvPolynomial (Fin 2) κ) (-charOnSection T c) -
        Polynomial.aeval (X 1 : MvPolynomial (Fin 2) κ) (-charOnSection T c) := by
    rw [additivePolyEval_mulDefect_eq_coboundary T T₁ hsub c hc d α hc1 hp (sectionMatrix_mem_points T _) (sectionMatrix_mem_points T _), firstCoordinate_sectionMatrix, firstCoordinate_sectionMatrix]
    simp only [map_neg]; ring
  have h2 : ∀ l, constantCoeff (mulDefect (sectionMatrix T (X 0 : MvPolynomial (Fin 2) κ))
      (sectionMatrix T (X 1 : MvPolynomial (Fin 2) κ)) (subTowerCoord T T₁ l)) = 0 := by
    intro l
    rw [constantCoeff_eq_aeval_zero, map_mulDefect, sectionMatrix_map, sectionMatrix_map]
    simp only [aeval_X, Pi.zero_apply]
    rw [sectionMatrix_zero]
    apply mulDefect_one_one_of_aeval_eq_zero
    rw [aeval_subTowerCoord, sectionAdjugateMul_eq_self_of_aeval_eq_zero T (aeval_entries_one_eq_zero_of_isCharacter T (isCharacter_firstCoordinate T) κ)]
    exact aeval_entries_one_eq_zero_of_isCharacter T₁ (hch l) κ
  exact hCL κ r d α han _ (-charOnSection T c) h1 h2

end

end Desingularization.SemistableReduction.AdditivePolynomials.CharacterSplitting
