import Desingularization.FunctorialResolution.JetTubes.DeterminantPolynomial
open MvPolynomial Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.GroupoidQuotient

universe u

namespace Desingularization.FunctorialResolution.JetTubes

noncomputable section

variable {k : Type u} [Field k] {r : ℕ}

structure IsGroupRepresentation {L : ℕ} (ρ : Matrix (Fin L) (Fin L) (MvPolynomial (GeneralLinearVariables r) k)) : Prop where
  map_mul : ∀ (B : Type u) [CommRing B] [Algebra k B] (g₀ g₁ : GL (Fin r) B) (u u' v v' : Bˣ),
    representationEval ρ (g₀ * g₁) (u * u') (v * v') = representationEval ρ g₀ u v * representationEval ρ g₁ u' v'
  map_one : representationEval ρ (1 : GL (Fin r) k) 1 1 = 1

theorem isUnit_eval_identity_detPoly : IsUnit (aeval (identityValue : Coordinate r 0 → k) (determinant r 0 k)) := by
  show IsUnit (eval identityValue (determinant r 0 k))
  rw [eval_identity_detPoly]
  exact isUnit_one

theorem valueMatrix_identity {L : ℕ} (ρ : Matrix (Fin L) (Fin L) (MvPolynomial (GeneralLinearVariables r) k)) (hρ : IsGroupRepresentation ρ) :
    valueMatrix ρ (aeval (identityValue : Coordinate r 0 → k)) isUnit_eval_identity_detPoly = 1 := by
  have hg : groupElement (aeval (identityValue : Coordinate r 0 → k)) isUnit_eval_identity_detPoly = 1 := by
    ext a b
    rw [groupElement_apply, aeval_X]
    simp [identityValue, Matrix.one_apply]
  have hu : unitU (aeval (identityValue : Coordinate r 0 → k)) isUnit_eval_identity_detPoly = 1 := by
    ext
    rw [unitU_val, aeval_X]
    simp [identityValue]
  have hv : unitV (aeval (identityValue : Coordinate r 0 → k)) isUnit_eval_identity_detPoly = 1 := by
    ext
    rw [unitV_val, aeval_X]
    simp [identityValue]
  rw [valueMatrix, hg, hu, hv]
  exact hρ.map_one

theorem valueMatrix_mul {L : ℕ} (ρ : Matrix (Fin L) (Fin L) (MvPolynomial (GeneralLinearVariables r) k)) (hρ : IsGroupRepresentation ρ)
    {B : Type u} [CommRing B] [Algebra k B] (ψ : MvPolynomial (Coordinate r 0 ⊕ Coordinate r 0) k →ₐ[k] B)
    (hM : IsUnit ((ψ.comp (comultiplication r 0 k)) (determinant r 0 k))) (hL : IsUnit ((ψ.comp (rename Sum.inl)) (determinant r 0 k)))
    (hR : IsUnit ((ψ.comp (rename Sum.inr)) (determinant r 0 k))) :
    valueMatrix ρ (ψ.comp (comultiplication r 0 k)) hM = valueMatrix ρ (ψ.comp (rename Sum.inl)) hL * valueMatrix ρ (ψ.comp (rename Sum.inr)) hR := by
  have hg : groupElement (ψ.comp (comultiplication r 0 k)) hM =
      groupElement (ψ.comp (rename Sum.inl)) hL * groupElement (ψ.comp (rename Sum.inr)) hR := by
    ext a b
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, groupElement_apply]
    simp [comultiplication, groupElement_apply, rename_X, map_sum]
  have hu : unitU (ψ.comp (comultiplication r 0 k)) hM =
      unitU (ψ.comp (rename Sum.inl)) hL * unitU (ψ.comp (rename Sum.inr)) hR := by
    ext
    simp [unitU_val, comultiplication, rename_X]
  have hv : unitV (ψ.comp (comultiplication r 0 k)) hM =
      unitV (ψ.comp (rename Sum.inl)) hL * unitV (ψ.comp (rename Sum.inr)) hR := by
    ext
    simp [unitV_val, comultiplication, rename_X]
  rw [valueMatrix, valueMatrix, valueMatrix, hg, hu, hv]
  exact hρ.map_mul B _ _ _ _ _ _

theorem comultiplication_numerator {L : ℕ} (ρ : Matrix (Fin L) (Fin L) (MvPolynomial (GeneralLinearVariables r) k)) (hρ : IsGroupRepresentation ρ) (l m : Fin L) :
    comultiplication r 0 k (numerator ρ l m) = ∑ c, rename Sum.inl (numerator ρ l c) * rename Sum.inr (numerator ρ c m) := by
  classical
  let ψ : MvPolynomial (Coordinate r 0 ⊕ Coordinate r 0) k →ₐ[k]
      FractionRing (MvPolynomial (Coordinate r 0 ⊕ Coordinate r 0) k) :=
    IsScalarTower.toAlgHom k _ _
  have hinj : Function.Injective ψ := IsFractionRing.injective _ _
  have hunit : ∀ p, p ≠ 0 → IsUnit (ψ p) := fun p hp => ((map_ne_zero_iff _ hinj).2 hp).isUnit
  have hd := detPoly_ne_zero (r := r) 0 k
  have hL : IsUnit ((ψ.comp (rename Sum.inl)) (determinant r 0 k)) :=
    hunit _ ((map_ne_zero_iff _ (rename_injective _ Sum.inl_injective)).2 hd)
  have hR : IsUnit ((ψ.comp (rename Sum.inr)) (determinant r 0 k)) :=
    hunit _ ((map_ne_zero_iff _ (rename_injective _ Sum.inr_injective)).2 hd)
  have hdet : ψ (comultiplication r 0 k (determinant r 0 k)) =
      ψ (rename Sum.inl (determinant r 0 k)) * ψ (rename Sum.inr (determinant r 0 k)) := by
    rw [comultiplication_detPoly, map_mul]
  have hM : IsUnit ((ψ.comp (comultiplication r 0 k)) (determinant r 0 k)) := by
    rw [AlgHom.comp_apply, hdet]
    exact hL.mul hR
  apply hinj
  have e := apply_numerator_eq ρ (ψ.comp (comultiplication r 0 k)) hM l m
  have eL := apply_numerator_eq ρ (ψ.comp (rename Sum.inl)) hL
  have eR := apply_numerator_eq ρ (ψ.comp (rename Sum.inr)) hR
  simp only [AlgHom.comp_apply] at e eL eR
  rw [e, hdet, valueMatrix_mul ρ hρ ψ hM hL hR, Matrix.mul_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_mul, eL, eR]
  ring

theorem comultiplication_rename_embedVariables {L : ℕ} (p : MvPolynomial (Coordinate r 0) k) :
    comultiplication r L k (rename (embedVariables r L) p) = rename (Sum.map (embedVariables r L) (embedVariables r L)) (comultiplication r 0 k p) := by
  have h : (comultiplication r L k).comp (rename (embedVariables r L)) =
      (rename (Sum.map (embedVariables r L) (embedVariables r L))).comp (comultiplication r 0 k) := by
    apply MvPolynomial.algHom_ext
    intro x
    cases x with
    | linear a b => simp [comultiplication, embedVariables, rename_X, map_sum]
    | firstTorus => simp [comultiplication, embedVariables, rename_X]
    | secondTorus => simp [comultiplication, embedVariables, rename_X]
    | translation l => exact l.elim0
  exact DFunLike.congr_fun h p

def gammaDataOfRepresentation {L : ℕ} (ρ : Matrix (Fin L) (Fin L) (MvPolynomial (GeneralLinearVariables r) k)) (hρ : IsGroupRepresentation ρ) : LinearRepresentationData k r L where
  matrix l m := rename (embedVariables r L) (numerator ρ l m)
  determinantExponent := denominatorExponent ρ
  vars_ne_translation l m x hx i := by
    classical
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ hx)
    exact embedVariables_ne_t y i
  eval_identity l m := by
    have e : (identityValue : Coordinate r L → k) ∘ embedVariables r L = identityValue := funext fun x => by
      cases x with
      | translation l => exact l.elim0
      | _ => rfl
    have h1 := apply_numerator_eq ρ (aeval identityValue) isUnit_eval_identity_detPoly l m
    rw [valueMatrix_identity ρ hρ, show aeval (identityValue : Coordinate r 0 → k) (determinant r 0 k) = eval identityValue (determinant r 0 k) from rfl,
      eval_identity_detPoly] at h1
    rw [eval_rename, e, show eval (identityValue : Coordinate r 0 → k) (numerator ρ l m) = aeval identityValue (numerator ρ l m) from rfl, h1]
    simp [Matrix.one_apply]
  comultiplication_eq l m := by
    have e : ∀ (f : Coordinate r 0 → Coordinate r 0 ⊕ Coordinate r 0) (f' : Coordinate r L → Coordinate r L ⊕ Coordinate r L),
        (∀ x, Sum.map (embedVariables r L) (embedVariables r L) (f x) = f' (embedVariables r L x)) → ∀ p : MvPolynomial (Coordinate r 0) k,
        rename f' (rename (embedVariables r L) p) = rename (Sum.map (embedVariables r L) (embedVariables r L)) (rename f p) := by
      intro f f' hf p
      rw [rename_rename, rename_rename]
      congr 1; congr 1; funext x; exact (hf x).symm
    rw [comultiplication_rename_embedVariables, comultiplication_numerator ρ hρ, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_mul, e Sum.inl Sum.inl (fun _ => rfl), e Sum.inr Sum.inr (fun _ => rfl)]

theorem gammaDataOfRepresentation_N {L : ℕ} (ρ : Matrix (Fin L) (Fin L) (MvPolynomial (GeneralLinearVariables r) k)) (hρ : IsGroupRepresentation ρ) (l m : Fin L) :
    (gammaDataOfRepresentation ρ hρ).matrix l m = rename (embedVariables r L) (numerator ρ l m) := rfl

theorem gammaDataOfRepresentation_n {L : ℕ} (ρ : Matrix (Fin L) (Fin L) (MvPolynomial (GeneralLinearVariables r) k)) (hρ : IsGroupRepresentation ρ) :
    (gammaDataOfRepresentation ρ hρ).determinantExponent = denominatorExponent ρ := rfl

variable {L1 : ℕ}

def extendedRepresentation (ρ1 : Matrix (Fin L1) (Fin L1) (MvPolynomial (GeneralLinearVariables r) k)) (M : ℕ) :
    Matrix (Fin (L1 + r)) (Fin (L1 + r)) (MvPolynomial (GeneralLinearVariables r) k) :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks ((X (Sum.inr (Sum.inr 1) : GeneralLinearVariables r) : MvPolynomial (GeneralLinearVariables r) k) ^ M • ρ1) 0 0
      ((X (Sum.inr (Sum.inr 1) : GeneralLinearVariables r) : MvPolynomial (GeneralLinearVariables r) k) ^ M •
        Matrix.of fun j i : Fin r => (X (Sum.inr (Sum.inl (i, j)) : GeneralLinearVariables r) : MvPolynomial (GeneralLinearVariables r) k)))

theorem evalRepresentation_extendedRepresentation (ρ1 : Matrix (Fin L1) (Fin L1) (MvPolynomial (GeneralLinearVariables r) k)) (M : ℕ) {B : Type u} [CommRing B]
    [Algebra k B] (g : GL (Fin r) B) (u v : Bˣ) :
    representationEval (extendedRepresentation ρ1 M) g u v = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (((u⁻¹ : Bˣ) : B) ^ M • representationEval ρ1 g u v) 0 0
        (((u⁻¹ : Bˣ) : B) ^ M • ((g⁻¹ : GL (Fin r) B) : Matrix (Fin r) (Fin r) B).transpose)) := by
  ext a b
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
  rcases a with a | a <;> rcases b with b | b <;>
    simp [representationEval, extendedRepresentation, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.map_apply, aeval_X]

theorem isGroupRepresentation_extendedRepresentation (ρ1 : Matrix (Fin L1) (Fin L1) (MvPolynomial (GeneralLinearVariables r) k)) (hρ1 : IsRepresentation ρ1) (M : ℕ) :
    IsGroupRepresentation (extendedRepresentation ρ1 M) := by
  refine ⟨fun B _ _ g₀ g₁ u u' v v' => ?_, ?_⟩
  · rw [evalRepresentation_extendedRepresentation, evalRepresentation_extendedRepresentation,
      evalRepresentation_extendedRepresentation, (hρ1 B).1]
    simp only [Matrix.reindex_apply]
    rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, mul_inv, mul_inv_rev, Units.val_mul, mul_pow, Matrix.transpose_mul]
    congr 2 <;> first | exact (smul_zero _).symm | rw [mul_comm (((u⁻¹ : Bˣ) : B) ^ M)]
  · rw [evalRepresentation_extendedRepresentation, (hρ1 k).2.1 1]
    simp [Matrix.reindex_apply, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

def extendedGammaData (ρ1 : Matrix (Fin L1) (Fin L1) (MvPolynomial (GeneralLinearVariables r) k)) (hρ1 : IsRepresentation ρ1) (M : ℕ) :
    LinearRepresentationData k r (L1 + r) :=
  gammaDataOfRepresentation (extendedRepresentation ρ1 M) (isGroupRepresentation_extendedRepresentation ρ1 hρ1 M)

end

end Desingularization.FunctorialResolution.JetTubes
