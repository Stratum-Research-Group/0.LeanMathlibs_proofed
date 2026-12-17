import Mathlib
import Desingularization.FunctorialResolution.VectorExtensionGroup.VectorExtensionGroup
import Desingularization.FunctorialResolution.GroupoidQuotient.QuotientConditions
open MvPolynomial Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.GroupoidQuotient

universe u

namespace Desingularization.FunctorialResolution.JetTubes

noncomputable section

variable {k : Type u} [Field k] {r : ℕ}

def embedVariables (r L : ℕ) : Coordinate r 0 → Coordinate r L
  | .linear a b => .linear a b
  | .firstTorus => .firstTorus
  | .secondTorus => .secondTorus
  | .translation l => l.elim0

theorem embedVariables_ne_t {L : ℕ} (x : Coordinate r 0) (i : Fin L) : embedVariables r L x ≠ Coordinate.translation i := by
  cases x with
  | linear a b => intro h; cases h
  | firstTorus => intro h; cases h
  | secondTorus => intro h; cases h
  | translation l => exact l.elim0

theorem apply_detPoly {L : ℕ} (R : Type*) [CommRing R] {B : Type*} [CommRing B] [Algebra R B]
    (ψ : MvPolynomial (Coordinate r L) R →ₐ[R] B) :
    ψ (determinant r L R) = (Matrix.of fun a b : Fin r => ψ (X (Coordinate.linear a b))).det * ψ (X Coordinate.firstTorus) * ψ (X Coordinate.secondTorus) := by
  rw [determinant, map_mul, map_mul, AlgHom.map_det]
  rfl

private theorem eval_identityValue_determinant (L : ℕ) (R : Type*) [CommRing R] :
    eval identityValue (determinant r L R) = 1 := by
  rw [determinant, map_mul, map_mul, RingHom.map_det]
  have hI : (eval identityValue).mapMatrix
      (Matrix.of fun a b : Fin r => (X (Coordinate.linear a b) : MvPolynomial (Coordinate r L) R)) = 1 := by
    ext a b
    simp [identityValue, Matrix.one_apply]
  rw [hI, Matrix.det_one]
  simp [identityValue]

theorem detPoly_ne_zero (L : ℕ) (R : Type*) [CommRing R] [IsDomain R] : determinant r L R ≠ 0 := by
  intro h
  have h1 := eval_identityValue_determinant (r := r) L R
  rw [h, map_zero] at h1
  exact zero_ne_one h1

theorem eval_identity_detPoly (L : ℕ) (R : Type*) [CommRing R] : eval identityValue (determinant r L R) = 1 := by
  exact eval_identityValue_determinant L R

theorem comultiplication_detPoly (L : ℕ) (R : Type*) [CommRing R] :
    comultiplication r L R (determinant r L R) = rename Sum.inl (determinant r L R) * rename Sum.inr (determinant r L R) := by
  have hA : ∀ (f : MvPolynomial (Coordinate r L) R →ₐ[R] MvPolynomial (Coordinate r L ⊕ Coordinate r L) R),
      f (Matrix.of fun a b : Fin r => (X (Coordinate.linear a b) : MvPolynomial (Coordinate r L) R)).det =
        (Matrix.of fun a b : Fin r => f (X (Coordinate.linear a b))).det := fun f => by
    rw [AlgHom.map_det]; rfl
  have hM : (Matrix.of fun a b : Fin r => comultiplication r L R (X (Coordinate.linear a b))) =
      (Matrix.of fun a b : Fin r => rename Sum.inl (X (Coordinate.linear a b) : MvPolynomial (Coordinate r L) R)) *
        (Matrix.of fun a b : Fin r => rename Sum.inr (X (Coordinate.linear a b) : MvPolynomial (Coordinate r L) R)) := by
    ext a b
    simp [comultiplication, Matrix.mul_apply]
  simp only [determinant, map_mul]
  rw [hA, hA, hA, hM, Matrix.det_mul]
  simp only [comultiplication, aeval_X, rename_X]
  ring

variable {B : Type u} [CommRing B] [Algebra k B]

theorem isUnit_det_apply_X_g (ψ : MvPolynomial (Coordinate r 0) k →ₐ[k] B) (h : IsUnit (ψ (determinant r 0 k))) :
    IsUnit (Matrix.of fun a b : Fin r => ψ (X (Coordinate.linear a b))).det := by
  rw [apply_detPoly k ψ] at h
  exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left h)

theorem isUnit_apply_X_u (ψ : MvPolynomial (Coordinate r 0) k →ₐ[k] B) (h : IsUnit (ψ (determinant r 0 k))) :
    IsUnit (ψ (X Coordinate.firstTorus)) := by
  rw [apply_detPoly k ψ] at h
  exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h)

theorem isUnit_apply_X_v (ψ : MvPolynomial (Coordinate r 0) k →ₐ[k] B) (h : IsUnit (ψ (determinant r 0 k))) :
    IsUnit (ψ (X Coordinate.secondTorus)) := by
  rw [apply_detPoly k ψ] at h
  exact isUnit_of_mul_isUnit_right h

def groupElement (ψ : MvPolynomial (Coordinate r 0) k →ₐ[k] B) (h : IsUnit (ψ (determinant r 0 k))) : GL (Fin r) B :=
  Matrix.GeneralLinearGroup.mk'' _ (isUnit_det_apply_X_g ψ h)

def unitU (ψ : MvPolynomial (Coordinate r 0) k →ₐ[k] B) (h : IsUnit (ψ (determinant r 0 k))) : Bˣ := (isUnit_apply_X_u ψ h).unit

def unitV (ψ : MvPolynomial (Coordinate r 0) k →ₐ[k] B) (h : IsUnit (ψ (determinant r 0 k))) : Bˣ := (isUnit_apply_X_v ψ h).unit

@[simp] theorem groupElement_apply (ψ : MvPolynomial (Coordinate r 0) k →ₐ[k] B) (h) (a b : Fin r) :
    (groupElement ψ h : Matrix (Fin r) (Fin r) B) a b = ψ (X (Coordinate.linear a b)) := rfl

@[simp] theorem unitU_val (ψ : MvPolynomial (Coordinate r 0) k →ₐ[k] B) (h) :
    ((unitU ψ h : Bˣ) : B) = ψ (X Coordinate.firstTorus) := rfl

@[simp] theorem unitV_val (ψ : MvPolynomial (Coordinate r 0) k →ₐ[k] B) (h) :
    ((unitV ψ h : Bˣ) : B) = ψ (X Coordinate.secondTorus) := rfl

def valueMatrix {L : ℕ} (ρ : Matrix (Fin L) (Fin L) (MvPolynomial (GeneralLinearVariables r) k)) (ψ : MvPolynomial (Coordinate r 0) k →ₐ[k] B)
    (h : IsUnit (ψ (determinant r 0 k))) : Matrix (Fin L) (Fin L) B :=
  representationEval ρ (groupElement ψ h) (unitU ψ h) (unitV ψ h)

theorem valueMatrix_congr {L : ℕ} (ρ : Matrix (Fin L) (Fin L) (MvPolynomial (GeneralLinearVariables r) k))
    {ψ ψ' : MvPolynomial (Coordinate r 0) k →ₐ[k] B} (e : ψ = ψ') (h : IsUnit (ψ (determinant r 0 k)))
    (h' : IsUnit (ψ' (determinant r 0 k))) : valueMatrix ρ ψ h = valueMatrix ρ ψ' h' := by
  subst e
  rfl

theorem evalRepresentation_map {L : ℕ} (ρ : Matrix (Fin L) (Fin L) (MvPolynomial (GeneralLinearVariables r) k)) {C : Type u} [CommRing C]
    [Algebra k C] (f : B →ₐ[k] C) (g : GL (Fin r) B) (u v : Bˣ) :
    (representationEval ρ g u v).map f = representationEval ρ (Matrix.GeneralLinearGroup.map (f : B →+* C) g) (Units.map (f : B →* C) u)
      (Units.map (f : B →* C) v) := by
  simp only [representationEval, Matrix.map_map]
  congr 1
  funext p
  simp only [Function.comp_apply]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 2
  funext x
  rcases x with ij | ij | i
  · simp
  · simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← map_inv]
    rfl
  · simp only [Sum.elim_inr]
    split_ifs <;> simp

theorem valueMatrix_map {L : ℕ} (ρ : Matrix (Fin L) (Fin L) (MvPolynomial (GeneralLinearVariables r) k))
    (ψ : MvPolynomial (Coordinate r 0) k →ₐ[k] B) (h : IsUnit (ψ (determinant r 0 k))) {C : Type u} [CommRing C] [Algebra k C]
    (f : B →ₐ[k] C) :
    (valueMatrix ρ ψ h).map f = valueMatrix ρ (f.comp ψ) (by simpa using h.map f) := by
  unfold valueMatrix
  rw [evalRepresentation_map]
  congr 1
  · ext a b
    simp
  · ext
    simp
  · ext
    simp

abbrev LocalizedCoordinateRing (r : ℕ) (k : Type u) [Field k] : Type u := Localization.Away (determinant r 0 k)

abbrev toLocalization : MvPolynomial (Coordinate r 0) k →ₐ[k] LocalizedCoordinateRing r k := IsScalarTower.toAlgHom k _ _

theorem isUnit_toLocalization_detPoly : IsUnit (toLocalization (determinant r 0 k)) := by
  exact IsLocalization.Away.algebraMap_isUnit _

theorem exists_numerator {L : ℕ} (ρ : Matrix (Fin L) (Fin L) (MvPolynomial (GeneralLinearVariables r) k)) :
    ∃ (n : ℕ) (N : Fin L → Fin L → MvPolynomial (Coordinate r 0) k), ∀ l m,
      toLocalization (N l m) = toLocalization (determinant r 0 k) ^ n * valueMatrix ρ toLocalization isUnit_toLocalization_detPoly l m := by
  obtain ⟨⟨_, n, rfl⟩, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers (determinant r 0 k))
    (fun p : Fin L × Fin L => valueMatrix ρ toLocalization isUnit_toLocalization_detPoly p.1 p.2)
  simp only [IsLocalization.IsInteger, RingHom.mem_rangeS] at hb
  choose N hN using hb
  refine ⟨n, fun l m => N (l, m), fun l m => ?_⟩
  have h1 := hN (l, m)
  simp only [Algebra.smul_def] at h1
  simpa using h1

def denominatorExponent {L : ℕ} (ρ : Matrix (Fin L) (Fin L) (MvPolynomial (GeneralLinearVariables r) k)) : ℕ := (exists_numerator ρ).choose

def numerator {L : ℕ} (ρ : Matrix (Fin L) (Fin L) (MvPolynomial (GeneralLinearVariables r) k)) :
    Fin L → Fin L → MvPolynomial (Coordinate r 0) k :=
  (exists_numerator ρ).choose_spec.choose

theorem toLocalization_numerator {L : ℕ} (ρ : Matrix (Fin L) (Fin L) (MvPolynomial (GeneralLinearVariables r) k)) (l m : Fin L) :
    toLocalization (numerator ρ l m) = toLocalization (determinant r 0 k) ^ denominatorExponent ρ * valueMatrix ρ toLocalization isUnit_toLocalization_detPoly l m := by
  exact (exists_numerator ρ).choose_spec.choose_spec l m

theorem apply_numerator_eq {L : ℕ} (ρ : Matrix (Fin L) (Fin L) (MvPolynomial (GeneralLinearVariables r) k))
    (ψ : MvPolynomial (Coordinate r 0) k →ₐ[k] B) (h : IsUnit (ψ (determinant r 0 k))) (l m : Fin L) :
    ψ (numerator ρ l m) = ψ (determinant r 0 k) ^ denominatorExponent ρ * valueMatrix ρ ψ h l m := by
  have hf : ∀ y : Submonoid.powers (determinant r 0 k), IsUnit (ψ y) := by
    rintro ⟨_, n, rfl⟩
    simpa using h.pow n
  let φ : LocalizedCoordinateRing r k →ₐ[k] B := IsLocalization.liftAlgHom (M := Submonoid.powers (determinant r 0 k)) hf
  have hφ : φ.comp toLocalization = ψ := by
    ext x
    simp [φ, IsLocalization.lift_eq]
  have key := congrArg φ (toLocalization_numerator ρ l m)
  rw [← AlgHom.comp_apply, hφ, map_mul, map_pow, ← AlgHom.comp_apply, hφ] at key
  rw [key]
  congr 1
  have h2 := congrFun (congrFun (valueMatrix_map ρ toLocalization isUnit_toLocalization_detPoly φ) l) m
  rw [Matrix.map_apply] at h2
  rw [h2]
  exact congrFun (congrFun (valueMatrix_congr ρ hφ _ h) l) m

end

end Desingularization.FunctorialResolution.JetTubes
