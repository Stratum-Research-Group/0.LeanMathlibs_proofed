import Desingularization.FunctorialResolution.OrbitSeparation.Definitions
import Desingularization.FunctorialResolution.OrbitSeparation.WordsAndWeights
universe u

namespace Desingularization.FunctorialResolution.OrbitSeparation

open Matrix

noncomputable section

variable {r P d : ℕ} (e' : Fin r → ℕ)

abbrev wordIndexEquiv (r P d : ℕ) : (Fin P × Word r d) ≃ Fin (Fintype.card (Fin P × Word r d)) :=
  Fintype.equivFin (Fin P × Word r d)

abbrev wordIndexCount (r P d : ℕ) : ℕ := Fintype.card (Fin P × Word r d)

section

variable {D : Type*} [CommRing D]

def wordAction (M : Matrix (Fin r) (Fin r) D) : Matrix (Fin (wordIndexCount r P d)) (Fin (wordIndexCount r P d)) D :=
  (wordActionOnPairs M : Matrix (Fin P × Word r d) _ D).submatrix (wordIndexEquiv r P d).symm (wordIndexEquiv r P d).symm

def weightAction (v : D) : Matrix (Fin (wordIndexCount r P d)) (Fin (wordIndexCount r P d)) D :=
  (weightActionOnPairs e' v : Matrix (Fin P × Word r d) _ D).submatrix (wordIndexEquiv r P d).symm (wordIndexEquiv r P d).symm

def weightedWordAction (M : Matrix (Fin r) (Fin r) D) (v : D) : Matrix (Fin (wordIndexCount r P d)) (Fin (wordIndexCount r P d)) D :=
  (weightedWordActionOnPairs e' M v : Matrix (Fin P × Word r d) _ D).submatrix (wordIndexEquiv r P d).symm (wordIndexEquiv r P d).symm

def degreeScaling (c : D) : Matrix (Fin (wordIndexCount r P d)) (Fin (wordIndexCount r P d)) D :=
  (diagonal fun i : Fin P × Word r d => c ^ (d - wordDegree i.2)).submatrix (wordIndexEquiv r P d).symm (wordIndexEquiv r P d).symm

lemma wordAction_mul (M M' : Matrix (Fin r) (Fin r) D) : (wordAction (M * M') : Matrix (Fin (wordIndexCount r P d)) _ D) = wordAction M * wordAction M' := by
  unfold wordAction
  rw [submatrix_mul_equiv, wordActionOnPairs_mul]

lemma wordAction_one : (wordAction (1 : Matrix (Fin r) (Fin r) D) : Matrix (Fin (wordIndexCount r P d)) _ D) = 1 := by
  unfold wordAction
  rw [wordActionOnPairs_one, submatrix_one_equiv]

lemma wordAction_map {D' : Type*} [CommRing D'] (φ : D →+* D') (M : Matrix (Fin r) (Fin r) D) :
    (wordAction M : Matrix (Fin (wordIndexCount r P d)) _ D).map φ = wordAction (M.map φ) := by
  unfold wordAction
  rw [← submatrix_map, wordActionOnPairs_map]

lemma weightAction_mul (v v' : D) : (weightAction e' (v * v') : Matrix (Fin (wordIndexCount r P d)) _ D) = weightAction e' v * weightAction e' v' := by
  unfold weightAction
  rw [submatrix_mul_equiv, weightActionOnPairs_mul]

lemma weightAction_one : (weightAction e' (1 : D) : Matrix (Fin (wordIndexCount r P d)) _ D) = 1 := by
  unfold weightAction
  rw [weightActionOnPairs_one, submatrix_one_equiv]

lemma weightedWordAction_eq (M : Matrix (Fin r) (Fin r) D) (v : D) :
    (weightedWordAction e' M v : Matrix (Fin (wordIndexCount r P d)) _ D) = wordAction M * weightAction e' v := by
  unfold weightedWordAction wordAction weightAction weightedWordActionOnPairs
  rw [submatrix_mul_equiv]

lemma wordAction_weightAction_comm (M : Matrix (Fin r) (Fin r) D) (v : D) :
    (wordAction M : Matrix (Fin (wordIndexCount r P d)) _ D) * weightAction e' v = weightAction e' v * wordAction M := by
  unfold wordAction weightAction
  rw [submatrix_mul_equiv, submatrix_mul_equiv, wordActionOnPairs_weightActionOnPairs_comm]

lemma weightedWordAction_mul (M M' : Matrix (Fin r) (Fin r) D) (v v' : D) :
    (weightedWordAction e' (M * M') (v * v') : Matrix (Fin (wordIndexCount r P d)) _ D) = weightedWordAction e' M v * weightedWordAction e' M' v' := by
  unfold weightedWordAction
  rw [submatrix_mul_equiv, weightedWordActionOnPairs_mul]

lemma weightedWordAction_one : (weightedWordAction e' (1 : Matrix (Fin r) (Fin r) D) 1 : Matrix (Fin (wordIndexCount r P d)) _ D) = 1 := by
  unfold weightedWordAction
  rw [weightedWordActionOnPairs_one, submatrix_one_equiv]

lemma weightAction_map {D' : Type*} [CommRing D'] (φ : D →+* D') (v : D) :
    (weightAction e' v : Matrix (Fin (wordIndexCount r P d)) _ D).map φ = weightAction e' (φ v) := by
  unfold weightAction weightActionOnPairs
  rw [← submatrix_map, diagonal_map (map_zero φ)]
  simp only [map_pow]

lemma weightedWordAction_map {D' : Type*} [CommRing D'] (φ : D →+* D') (M : Matrix (Fin r) (Fin r) D) (v : D) :
    (weightedWordAction e' M v : Matrix (Fin (wordIndexCount r P d)) _ D).map φ = weightedWordAction e' (M.map φ) (φ v) := by
  rw [weightedWordAction_eq, weightedWordAction_eq, Matrix.map_mul, wordAction_map, weightAction_map]

lemma weightedWordAction_isDiag (M : Matrix (Fin r) (Fin r) D) (hM : M.IsDiag) (v : D) :
    (weightedWordAction e' M v : Matrix (Fin (wordIndexCount r P d)) _ D).IsDiag := by
  unfold weightedWordAction
  exact (weightedWordActionOnPairs_isDiag e' M hM v).submatrix (Equiv.injective _)

lemma degreeScaling_map {D' : Type*} [CommRing D'] (φ : D →+* D') (c : D) :
    (degreeScaling c : Matrix (Fin (wordIndexCount r P d)) _ D).map φ = degreeScaling (φ c) := by
  unfold degreeScaling
  rw [← submatrix_map, diagonal_map (map_zero φ)]
  simp only [map_pow]

lemma inv_pow_mul_pow_sub (δ : Dˣ) (a b : ℕ) (h : a ≤ b) :
    ((δ⁻¹ : Dˣ) : D) ^ b * (δ : D) ^ (b - a) = ((δ⁻¹ : Dˣ) : D) ^ a := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pow_add, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]

lemma wordAction_inv (g : GL (Fin r) D) :
    (wordAction ((g⁻¹ : GL (Fin r) D) : Matrix (Fin r) (Fin r) D) : Matrix (Fin (wordIndexCount r P d)) _ D) =
      ((((Matrix.GeneralLinearGroup.det g)⁻¹ : Dˣ) : D) ^ d) •
        ((wordAction (adjugate (g : Matrix (Fin r) (Fin r) D)) : Matrix (Fin (wordIndexCount r P d)) (Fin (wordIndexCount r P d)) D) *
          (degreeScaling (Matrix.GeneralLinearGroup.det g : D) : Matrix (Fin (wordIndexCount r P d)) (Fin (wordIndexCount r P d)) D)) := by
  have hinv : ((g⁻¹ : GL (Fin r) D) : Matrix (Fin r) (Fin r) D) =
      (((Matrix.GeneralLinearGroup.det g)⁻¹ : Dˣ) : D) • adjugate (g : Matrix (Fin r) (Fin r) D) := by
    rw [Matrix.coe_units_inv, Matrix.inv_def, ← Matrix.GeneralLinearGroup.val_det_apply, Ring.inverse_unit]
  rw [hinv]
  unfold wordAction degreeScaling
  rw [submatrix_mul_equiv]
  ext i j
  simp only [Matrix.smul_apply, submatrix_apply, mul_diagonal, wordActionOnPairs, smul_eq_mul]
  split_ifs with hij
  · rw [wordMatrix_smul, ← inv_pow_mul_pow_sub (Matrix.GeneralLinearGroup.det g) _ d (wordDegree_le _)]
    ring
  · simp

end

section

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]

def genericGroupMatrix (k : Type u) [Field k] (r : ℕ) : Matrix (Fin r) (Fin r) (MvPolynomial (GroupUnitVariables r) k) :=
  Matrix.of fun a b => MvPolynomial.X (Sum.inl (a, b))

def wordRepresentation (k : Type u) [Field k] (P d : ℕ) : Matrix (Fin (wordIndexCount r P d)) (Fin (wordIndexCount r P d)) (MvPolynomial (GroupUnitVariables r) k) :=
  weightedWordAction e' (genericGroupMatrix k r) (MvPolynomial.X (Sum.inr (Sum.inr 1)))

lemma evaluateRepresentation_wordRepresentation {D : Type u} [CommRing D] [Algebra k D] (g₀ : GL (Fin r) D) (u : Dˣ) :
    evaluateRepresentation (wordRepresentation e' k P d) g₀ u = weightedWordAction e' (g₀ : Matrix (Fin r) (Fin r) D) ((u⁻¹ : Dˣ) : D) := by
  unfold evaluateRepresentation wordRepresentation
  refine (weightedWordAction_map e' (MvPolynomial.aeval _ : MvPolynomial (GroupUnitVariables r) k →ₐ[k] D).toRingHom _ _).trans ?_
  congr 1
  · ext a b
    simp [genericGroupMatrix]
  · simp

lemma isDiagonalPreservingRepresentation_wordRepresentation : IsDiagonalPreservingRepresentation (wordRepresentation e' k P d (r := r)) := by
  intro D _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [evaluateRepresentation_wordRepresentation]
    simpa using weightedWordAction_one (D := D) e' (P := P) (d := d)
  · intro g₀ g₁ u u'
    rw [evaluateRepresentation_wordRepresentation, evaluateRepresentation_wordRepresentation,
      evaluateRepresentation_wordRepresentation, Units.val_mul, mul_inv, Units.val_mul, weightedWordAction_mul]
  · intro g₀ u h
    rw [evaluateRepresentation_wordRepresentation]
    exact weightedWordAction_isDiag e' _ h _

def genericMatrix (R : Type u) [CommRing R] (r : ℕ) : Matrix (Fin r) (Fin r) (MvPolynomial (Fin r × Fin r) R) :=
  Matrix.of fun a b => MvPolynomial.X (a, b)

def polynomialKernel {dl : ℕ} (Kb : Matrix (Fin (wordIndexCount r P d)) (Fin dl) R) :
    Matrix (Fin (wordIndexCount r P d)) (Fin dl) (MvPolynomial (Fin r × Fin r) R) :=
  ((wordAction (adjugate (genericMatrix R r)) : Matrix (Fin (wordIndexCount r P d)) (Fin (wordIndexCount r P d)) (MvPolynomial (Fin r × Fin r) R)) *
    (degreeScaling (genericMatrix R r).det : Matrix (Fin (wordIndexCount r P d)) (Fin (wordIndexCount r P d)) (MvPolynomial (Fin r × Fin r) R)) *
    (Kb.map MvPolynomial.C : Matrix (Fin (wordIndexCount r P d)) (Fin dl) (MvPolynomial (Fin r × Fin r) R)) :
    Matrix (Fin (wordIndexCount r P d)) (Fin dl) (MvPolynomial (Fin r × Fin r) R))

lemma evaluateTwisted_polynomialKernel {dl : ℕ} (Kb : Matrix (Fin (wordIndexCount r P d)) (Fin dl) R) {D : Type u} [CommRing D] [Algebra k D]
    (σ : R →ₐ[k] D) (g : GL (Fin r) D) :
    evaluateTwisted (k := k) (polynomialKernel Kb) d σ g =
      (wordAction ((g⁻¹ : GL (Fin r) D) : Matrix (Fin r) (Fin r) D) : Matrix (Fin (wordIndexCount r P d)) (Fin (wordIndexCount r P d)) D) *
        (Kb.map σ : Matrix (Fin (wordIndexCount r P d)) (Fin dl) D) := by
  set ψ : MvPolynomial (Fin r × Fin r) R →+* D :=
    MvPolynomial.eval₂Hom σ.toRingHom fun ij => (g : Matrix (Fin r) (Fin r) D) ij.1 ij.2 with hψ
  have hG : (genericMatrix R r).map ψ = (g : Matrix (Fin r) (Fin r) D) := by
    ext a b
    simp [hψ, genericMatrix]
  have hadj : (adjugate (genericMatrix R r)).map ψ = adjugate (g : Matrix (Fin r) (Fin r) D) := by
    rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply, hG]
  have hdet : ψ (genericMatrix R r).det = (g : Matrix (Fin r) (Fin r) D).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hG]
  have hK : (Kb.map MvPolynomial.C).map ψ = Kb.map σ := by
    ext i j
    simp [hψ]
  unfold evaluateTwisted polynomialKernel
  rw [wordAction_inv]
  simp only [Matrix.smul_mul, Matrix.GeneralLinearGroup.val_det_apply]
  congr 1
  change Matrix.map _ ψ = _
  simp only [Matrix.map_mul, wordAction_map, degreeScaling_map, hadj, hdet, hK]

end

end

end Desingularization.FunctorialResolution.OrbitSeparation
