import Desingularization.LogResolution.OrthonormalPBasis.SectionMatrix
open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.AdditiveSplitting

section
variable {κ : Type u} [Field κ] {m : ℕ}

noncomputable def multiplicativityDefect {R : Type u} [CommRing R] [Algebra κ R] (g g' : Matrix (Fin m) (Fin m) R)
    (P : MvPolynomial (Fin m × Fin m) κ) : R :=
  aeval (entries (g * g')) P - aeval (entries g) P - aeval (entries g') P

theorem map_multiplicativityDefect {B R : Type u} [CommRing B] [Algebra κ B] [CommRing R] [Algebra κ R]
    (φ : B →ₐ[κ] R) (g g' : Matrix (Fin m) (Fin m) B) (P : MvPolynomial (Fin m × Fin m) κ) :
    φ (multiplicativityDefect g g' P) = multiplicativityDefect (g.map φ) (g'.map φ) P := by
  simp only [multiplicativityDefect, map_sub, ← aeval_entries_map, Matrix.map_mul]

theorem multiplicativityDefect_one_eq_zero {R : Type u} [CommRing R] [Algebra κ R] (P : MvPolynomial (Fin m × Fin m) κ)
    (h : aeval (entries (1 : Matrix (Fin m) (Fin m) R)) P = 0) : multiplicativityDefect (1 : Matrix (Fin m) (Fin m) R) 1 P = 0 := by
  simp [multiplicativityDefect, h]

theorem constantCoeff_eq_aeval_zero {σ : Type} (P : MvPolynomial σ κ) :
    constantCoeff P = aeval (0 : σ → κ) P := by
  have h : eval (0 : σ → κ) P = constantCoeff P := by rw [eval_zero]
  rw [← h, ← coe_aeval_eq_eval]; rfl

variable {p : ℕ} {n : ℕ} (T : UnipotentCoordinateTower κ m (1 + n)) {r e' : ℕ} (T₁ : UnipotentCoordinateTower κ m (r + e'))
  (hsub : ∀ (R : Type u) [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R),
    g ∈ T₁.points R ↔ g ∈ T.points R ∧ aeval (entries g) (T.ξ (firstIndex n)) = 0)
  (hch : ∀ l, T₁.IsCharacter (T₁.ξ (Fin.castAdd e' l)))
  (c : MvPolynomial (Fin m × Fin m) κ) (hc : T.IsCharacter c) (d : Fin r → ℕ) (α : Fin r → ℕ → κ)
  (hc1 : ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ T₁.points R,
    aeval (entries g) c = evalAdditivePolynomial p d α fun l => aeval (entries g) (T₁.ξ (Fin.castAdd e' l)))

noncomputable def subTowerCoordinates (l : Fin r) : MvPolynomial (Fin m × Fin m) κ :=
  aeval (entries (genericNormalizedMatrix T)) (T₁.ξ (Fin.castAdd e' l))

theorem aeval_entries_subTowerCoordinates {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) (l : Fin r) :
    aeval (entries g) (subTowerCoordinates T T₁ l) = aeval (entries (normalizedMatrix T g)) (T₁.ξ (Fin.castAdd e' l)) := aeval_entries_aeval_genericNormalizedMatrix T g _

include hsub hc hc1 in
theorem aeval_entries_eq_charOnSection_add_evalAdditivePolynomial {R : Type u} [CommRing R] [Algebra κ R] {g : Matrix (Fin m) (Fin m) R} (hg : g ∈ T.points R) :
    aeval (entries g) c = Polynomial.aeval (aeval (entries g) (T.ξ (firstIndex n))) (charOnSection T c) +
      evalAdditivePolynomial p d α (fun l => aeval (entries g) (subTowerCoordinates T T₁ l)) := by
  have hm := normalizedMatrix_mem_points_and_coord_eq_zero T hg
  have h1 : normalizedMatrix T g ∈ T₁.points R := (hsub R _).2 hm
  conv_lhs => rw [eq_sectionMatrix_mul_normalizedMatrix T g]
  rw [hc R _ (sectionMatrix_mem_points T _) _ hm.1, aeval_entries_sectionMatrix_eq_charOnSection, hc1 R _ h1]
  simp only [aeval_entries_subTowerCoordinates]

include hsub hc hc1 in
theorem evalAdditivePolynomial_multiplicativityDefect (hp : p.Prime) [CharP κ p] {R : Type u} [CommRing R] [Algebra κ R]
    {g g' : Matrix (Fin m) (Fin m) R} (hg : g ∈ T.points R) (hg' : g' ∈ T.points R) :
    evalAdditivePolynomial p d α (fun l => multiplicativityDefect g g' (subTowerCoordinates T T₁ l)) =
      Polynomial.aeval (aeval (entries g) (T.ξ (firstIndex n))) (charOnSection T c) +
        Polynomial.aeval (aeval (entries g') (T.ξ (firstIndex n))) (charOnSection T c) -
        Polynomial.aeval (aeval (entries g) (T.ξ (firstIndex n)) + aeval (entries g') (T.ξ (firstIndex n))) (charOnSection T c) := by
  have hf : (fun l => multiplicativityDefect g g' (subTowerCoordinates T T₁ l)) = (fun l => aeval (entries (g * g')) (subTowerCoordinates T T₁ l)) -
      (fun l => aeval (entries g) (subTowerCoordinates T T₁ l)) - (fun l => aeval (entries g') (subTowerCoordinates T T₁ l)) := rfl
  rw [hf, evalAdditivePolynomial_sub hp, evalAdditivePolynomial_sub hp]
  have a1 := aeval_entries_eq_charOnSection_add_evalAdditivePolynomial T T₁ hsub c hc d α hc1 (mul_mem T hg hg')
  have a2 := aeval_entries_eq_charOnSection_add_evalAdditivePolynomial T T₁ hsub c hc d α hc1 hg
  have a3 := aeval_entries_eq_charOnSection_add_evalAdditivePolynomial T T₁ hsub c hc d α hc1 hg'
  have a4 := hc R g hg g' hg'
  rw [coord_firstIndex_mul T hg hg'] at a1
  linear_combination a2 + a3 + a4 - a1

end

section
variable {κ : Type u} [Field κ] {m : ℕ}
variable {p : ℕ} {n : ℕ} (T : UnipotentCoordinateTower κ m (1 + n)) {r e' : ℕ} (T₁ : UnipotentCoordinateTower κ m (r + e'))
  (hsub : ∀ (R : Type u) [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R),
    g ∈ T₁.points R ↔ g ∈ T.points R ∧ aeval (entries g) (T.ξ (firstIndex n)) = 0)
  (hch : ∀ l, T₁.IsCharacter (T₁.ξ (Fin.castAdd e' l)))
  (c : MvPolynomial (Fin m × Fin m) κ) (hc : T.IsCharacter c) (d : Fin r → ℕ) (α : Fin r → ℕ → κ)
  (hc1 : ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ T₁.points R,
    aeval (entries g) c = evalAdditivePolynomial p d α fun l => aeval (entries g) (T₁.ξ (Fin.castAdd e' l)))

include hsub hc hc1 in
theorem multiplicativityDefect_generic_eq_sectionMatrix (hp : p.Prime) [CharP κ p] (hPA : PolyMapToAnisotropicKernelEqZero.{u} p) (han : IsAnisotropicPrincipalPart p d α) (l : Fin r) :
    multiplicativityDefect (T.S.map (aeval fun i => (X (Sum.inl i) : MvPolynomial (Fin (1 + n) ⊕ Fin (1 + n)) κ)))
      (T.S.map (aeval fun i => (X (Sum.inr i) : MvPolynomial (Fin (1 + n) ⊕ Fin (1 + n)) κ)))
      (subTowerCoordinates T T₁ l) =
    multiplicativityDefect (sectionMatrix T (X (Sum.inl (firstIndex n)) : MvPolynomial (Fin (1 + n) ⊕ Fin (1 + n)) κ))
      (sectionMatrix T (X (Sum.inr (firstIndex n)) : MvPolynomial (Fin (1 + n) ⊕ Fin (1 + n)) κ)) (subTowerCoordinates T T₁ l) := by
  have hD := hPA κ r d α han (Fin (1 + n) ⊕ Fin (1 + n))
    (fun l => multiplicativityDefect (T.S.map (aeval fun i => (X (Sum.inl i) : MvPolynomial (Fin (1 + n) ⊕ Fin (1 + n)) κ)))
      (T.S.map (aeval fun i => (X (Sum.inr i) : MvPolynomial (Fin (1 + n) ⊕ Fin (1 + n)) κ)))
      (subTowerCoordinates T T₁ l) -
    multiplicativityDefect (sectionMatrix T (X (Sum.inl (firstIndex n)) : MvPolynomial (Fin (1 + n) ⊕ Fin (1 + n)) κ))
      (sectionMatrix T (X (Sum.inr (firstIndex n)) : MvPolynomial (Fin (1 + n) ⊕ Fin (1 + n)) κ)) (subTowerCoordinates T T₁ l)) ?_ ?_
  · exact sub_eq_zero.mp (congrFun hD l)
  · rw [show ∀ (a b : Fin r → MvPolynomial (Fin (1 + n) ⊕ Fin (1 + n)) κ),
        (fun l => a l - b l) = a - b from fun _ _ => rfl, evalAdditivePolynomial_sub hp,
      evalAdditivePolynomial_multiplicativityDefect T T₁ hsub c hc d α hc1 hp (matrix_map_aeval_mem_points T _) (matrix_map_aeval_mem_points T _),
      evalAdditivePolynomial_multiplicativityDefect T T₁ hsub c hc d α hc1 hp (sectionMatrix_mem_points T _) (sectionMatrix_mem_points T _)]
    simp only [aeval_entries_matrix_map_aeval_coord, coord_firstIndex_sectionMatrix, sub_self]
  · intro l
    rw [constantCoeff_eq_aeval_zero, map_sub, map_multiplicativityDefect, map_multiplicativityDefect, map_map_aeval, map_map_aeval, sectionMatrix_map,
      sectionMatrix_map]
    simp only [aeval_X, Pi.zero_apply]
    rw [sectionMatrix_zero, show (aeval fun _ : Fin (1 + n) => (0 : κ)) = aeval (0 : Fin (1 + n) → κ) from rfl,
      matrix_map_aeval_zero T κ, sub_self]

include hsub hc hc1 in
theorem multiplicativityDefect_eq_sectionMatrix (hp : p.Prime) [CharP κ p] (hPA : PolyMapToAnisotropicKernelEqZero.{u} p) (han : IsAnisotropicPrincipalPart p d α) {R : Type u}
    [CommRing R] [Algebra κ R] {g g' : Matrix (Fin m) (Fin m) R} (hg : g ∈ T.points R)
    (hg' : g' ∈ T.points R) (l : Fin r) :
    multiplicativityDefect g g' (subTowerCoordinates T T₁ l) = multiplicativityDefect (sectionMatrix T (aeval (entries g) (T.ξ (firstIndex n)))) (sectionMatrix T (aeval (entries g') (T.ξ (firstIndex n))))
      (subTowerCoordinates T T₁ l) := by
  have h := congrArg (aeval (Sum.elim (fun i => aeval (entries g) (T.ξ i)) (fun i => aeval (entries g') (T.ξ i))))
    (multiplicativityDefect_generic_eq_sectionMatrix T T₁ hsub c hc d α hc1 hp hPA han l)
  rw [map_multiplicativityDefect, map_multiplicativityDefect, map_map_aeval, map_map_aeval, sectionMatrix_map, sectionMatrix_map] at h
  simp only [aeval_X, Sum.elim_inl, Sum.elim_inr] at h
  rw [← eq_matrix_map_aeval_coord_of_mem_points T hg, ← eq_matrix_map_aeval_coord_of_mem_points T hg'] at h
  exact h

include hsub hch hc hc1 in
theorem exists_multiplicativityDefect_sectionMatrix_eq (hp : p.Prime) [CharP κ p] (hCL : CoboundaryOfAnisotropicImageCoboundary.{u} p) (han : IsAnisotropicPrincipalPart p d α) :
    ∃ e : Fin r → Polynomial κ, (∀ l, (e l).coeff 0 = 0) ∧ ∀ l,
      multiplicativityDefect (sectionMatrix T (X 0 : MvPolynomial (Fin 2) κ)) (sectionMatrix T (X 1 : MvPolynomial (Fin 2) κ)) (subTowerCoordinates T T₁ l) =
        Polynomial.aeval (X 0 + X 1 : MvPolynomial (Fin 2) κ) (e l) -
          Polynomial.aeval (X 0 : MvPolynomial (Fin 2) κ) (e l) -
          Polynomial.aeval (X 1 : MvPolynomial (Fin 2) κ) (e l) := by
  have h1 : evalAdditivePolynomial p d α (fun l => multiplicativityDefect (sectionMatrix T (X 0 : MvPolynomial (Fin 2) κ))
      (sectionMatrix T (X 1 : MvPolynomial (Fin 2) κ)) (subTowerCoordinates T T₁ l)) =
      Polynomial.aeval (X 0 + X 1 : MvPolynomial (Fin 2) κ) (-charOnSection T c) -
        Polynomial.aeval (X 0 : MvPolynomial (Fin 2) κ) (-charOnSection T c) -
        Polynomial.aeval (X 1 : MvPolynomial (Fin 2) κ) (-charOnSection T c) := by
    rw [evalAdditivePolynomial_multiplicativityDefect T T₁ hsub c hc d α hc1 hp (sectionMatrix_mem_points T _) (sectionMatrix_mem_points T _), coord_firstIndex_sectionMatrix, coord_firstIndex_sectionMatrix]
    simp only [map_neg]; ring
  have h2 : ∀ l, constantCoeff (multiplicativityDefect (sectionMatrix T (X 0 : MvPolynomial (Fin 2) κ))
      (sectionMatrix T (X 1 : MvPolynomial (Fin 2) κ)) (subTowerCoordinates T T₁ l)) = 0 := by
    intro l
    rw [constantCoeff_eq_aeval_zero, map_multiplicativityDefect, sectionMatrix_map, sectionMatrix_map]
    simp only [aeval_X, Pi.zero_apply]
    rw [sectionMatrix_zero]
    apply multiplicativityDefect_one_eq_zero
    rw [aeval_entries_subTowerCoordinates, normalizedMatrix_eq_self_of_coord_eq_zero T (aeval_entries_one_eq_zero_of_isCharacter T (isCharacter_coord_firstIndex T) κ)]
    exact aeval_entries_one_eq_zero_of_isCharacter T₁ (hch l) κ
  exact hCL κ r d α han _ (-charOnSection T c) h1 h2

end

end Desingularization.LogResolution.AdditivePolynomials.AdditiveSplitting
