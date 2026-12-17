import Desingularization.FunctorialResolution.PluckerQuotient.SortedRowMinors
import Desingularization.FunctorialResolution.OrbitSeparation.Definitions
universe u

namespace Desingularization.FunctorialResolution.PluckerQuotient

open Matrix Desingularization.FunctorialResolution.PluckerCoordinates Desingularization.FunctorialResolution.OrbitSeparation

noncomputable section

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] {r n dl : ℕ}

lemma evaluateRepresentation_map (ρ : Matrix (Fin n) (Fin n) (MvPolynomial (GroupUnitVariables r) k)) {D₁ D₂ : Type u} [CommRing D₁] [Algebra k D₁]
    [CommRing D₂] [Algebra k D₂] (φ : D₁ →ₐ[k] D₂) (g₀ : GL (Fin r) D₁) (u : D₁ˣ) :
    evaluateRepresentation ρ (GeneralLinearGroup.map φ.toRingHom g₀) (Units.map φ.toRingHom.toMonoidHom u) = (evaluateRepresentation ρ g₀ u).map φ := by
  ext i j
  simp only [evaluateRepresentation, Matrix.map_apply]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 2
  funext x
  rcases x with ij | ij | i
  · simp [Matrix.GeneralLinearGroup.map_apply]
  · simp only [Sum.elim_inr, Sum.elim_inl]
    rw [← Matrix.GeneralLinearGroup.map_inv]
    exact Matrix.GeneralLinearGroup.map_apply _ _ _ _
  · simp only [Sum.elim_inr]
    split_ifs
    · rfl
    · rw [← map_inv]
      rfl

def kernelAtIdentity (Kmat : Matrix (Fin n) (Fin dl) (MvPolynomial (Fin r × Fin r) R)) : Matrix (Fin n) (Fin dl) R :=
  Kmat.map (MvPolynomial.eval fun ij => (1 : Matrix (Fin r) (Fin r) R) ij.1 ij.2)

lemma evaluateTwisted_one (Kmat : Matrix (Fin n) (Fin dl) (MvPolynomial (Fin r × Fin r) R)) (N : ℕ) {D : Type u} [CommRing D]
    [Algebra k D] (σ : R →ₐ[k] D) : evaluateTwisted Kmat N σ 1 = (kernelAtIdentity Kmat).map σ := by
  ext i j
  simp only [evaluateTwisted, kernelAtIdentity, map_one, inv_one, Units.val_one, one_pow, one_smul,
    Matrix.map_apply]
  show _ = σ.toRingHom (MvPolynomial.eval₂ (RingHom.id R) _ (Kmat i j))
  rw [MvPolynomial.eval₂_comp_left, RingHom.comp_id]
  congr 1
  funext ij
  simp only [Function.comp_apply, Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply]
  split_ifs <;> simp

def pluckerPoint (ρW : Matrix (Fin n) (Fin n) (MvPolynomial (GroupUnitVariables r) k))
    (Kmat : Matrix (Fin n) (Fin dl) (MvPolynomial (Fin r × Fin r) R)) {D : Type u} [CommRing D] [Algebra k D]
    (σ : R →ₐ[k] D) (g : GL (Fin r) D) : (Fin dl ↪o Fin n) → D :=
  pluckerVector (evaluateRepresentation ρW g⁻¹ 1 * (kernelAtIdentity Kmat).map σ)

lemma pluckerPoint_map (ρW : Matrix (Fin n) (Fin n) (MvPolynomial (GroupUnitVariables r) k))
    (Kmat : Matrix (Fin n) (Fin dl) (MvPolynomial (Fin r × Fin r) R)) {D₁ D₂ : Type u} [CommRing D₁] [Algebra k D₁]
    [CommRing D₂] [Algebra k D₂] (φ : D₁ →ₐ[k] D₂) (σ : R →ₐ[k] D₁) (g : GL (Fin r) D₁) :
    pluckerPoint ρW Kmat (φ.comp σ) (GeneralLinearGroup.map φ.toRingHom g) = fun s => φ (pluckerPoint ρW Kmat σ g s) := by
  have h1 : (GeneralLinearGroup.map φ.toRingHom g)⁻¹ = GeneralLinearGroup.map φ.toRingHom g⁻¹ :=
    (Matrix.GeneralLinearGroup.map_inv _ g).symm
  have h2 : (1 : D₂ˣ) = Units.map φ.toRingHom.toMonoidHom 1 := (map_one _).symm
  funext s
  simp only [pluckerPoint]
  rw [h1, h2, evaluateRepresentation_map, AlgHom.coe_comp, ← Matrix.map_map, ← AlgHom.coe_toRingHom,
    ← Matrix.map_mul]
  simp only [pluckerVector, AlgHom.coe_toRingHom]
  exact (map_rowMinor φ.toRingHom _ s).symm

section

variable (R r)

abbrev genericDet : MvPolynomial (Fin r × Fin r) R := (Matrix.of fun i j => MvPolynomial.X (i, j)).det

abbrev UniversalFrameRing : Type u := Localization.Away (genericDet R r)

def universalMatrix : Matrix (Fin r) (Fin r) (UniversalFrameRing R r) := Matrix.of fun i j => algebraMap (MvPolynomial (Fin r × Fin r) R) (UniversalFrameRing R r) (MvPolynomial.X (i, j))

lemma det_universalMatrix : (universalMatrix R r).det = algebraMap _ (UniversalFrameRing R r) (genericDet R r) := by
  show _ = algebraMap _ (UniversalFrameRing R r) (Matrix.det _)
  rw [RingHom.map_det]
  rfl

def universalFrame : GL (Fin r) (UniversalFrameRing R r) :=
  ((Matrix.isUnit_iff_isUnit_det _).2 (by rw [det_universalMatrix]; exact IsLocalization.Away.algebraMap_isUnit _) :
    IsUnit (universalMatrix R r)).unit

lemma coe_universalFrame : ((universalFrame R r : GL (Fin r) (UniversalFrameRing R r)) : Matrix (Fin r) (Fin r) (UniversalFrameRing R r)) = universalMatrix R r := by
  exact IsUnit.unit_spec _

variable (k) in
def universalBase : R →ₐ[k] UniversalFrameRing R r :=
  (IsScalarTower.toAlgHom k (MvPolynomial (Fin r × Fin r) R) (UniversalFrameRing R r)).comp (IsScalarTower.toAlgHom k R _)

variable {R r}

lemma eval₂_genericDet {D : Type u} [CommRing D] (σ : R →+* D) (g : GL (Fin r) D) :
    MvPolynomial.eval₂ σ (fun ij => (g : Matrix (Fin r) (Fin r) D) ij.1 ij.2) (genericDet R r) =
      ((GeneralLinearGroup.det g : Dˣ) : D) := by
  show MvPolynomial.eval₂ _ _ (Matrix.det _) = _
  rw [← MvPolynomial.coe_eval₂Hom, RingHom.map_det, Matrix.GeneralLinearGroup.val_det_apply]
  congr 1
  ext i j
  simp

lemma isUnit_eval_genericDet {D : Type u} [CommRing D] (σ : R →+* D) (g : GL (Fin r) D) :
    IsUnit ((MvPolynomial.eval₂Hom σ (fun ij => (g : Matrix (Fin r) (Fin r) D) ij.1 ij.2)) (genericDet R r)) := by
  rw [MvPolynomial.coe_eval₂Hom, eval₂_genericDet]
  exact Units.isUnit _

def universalEval {D : Type u} [CommRing D] [Algebra k D] (σ : R →ₐ[k] D) (g : GL (Fin r) D) : UniversalFrameRing R r →ₐ[k] D :=
  { IsLocalization.Away.lift (genericDet R r)
      (g := MvPolynomial.eval₂Hom σ.toRingHom (fun ij => (g : Matrix (Fin r) (Fin r) D) ij.1 ij.2))
      (isUnit_eval_genericDet σ.toRingHom g) with
    commutes' := fun c => by
      show IsLocalization.Away.lift _ _ (algebraMap k (UniversalFrameRing R r) c) = _
      rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin r × Fin r) R) (UniversalFrameRing R r),
        IsLocalization.Away.lift_eq]
      simp [MvPolynomial.algebraMap_apply] }

lemma universalEval_algebraMap {D : Type u} [CommRing D] [Algebra k D] (σ : R →ₐ[k] D) (g : GL (Fin r) D)
    (q : MvPolynomial (Fin r × Fin r) R) :
    universalEval σ g (algebraMap _ (UniversalFrameRing R r) q) = MvPolynomial.eval₂ σ.toRingHom
      (fun ij => (g : Matrix (Fin r) (Fin r) D) ij.1 ij.2) q := by
  exact IsLocalization.Away.lift_eq (hg := isUnit_eval_genericDet σ.toRingHom g) (a := q)

lemma universalEval_comp_universalBase {D : Type u} [CommRing D] [Algebra k D] (σ : R →ₐ[k] D) (g : GL (Fin r) D) :
    (universalEval σ g).comp (universalBase k R r) = σ := by
  ext x
  show universalEval σ g (algebraMap _ (UniversalFrameRing R r) (algebraMap R (MvPolynomial (Fin r × Fin r) R) x)) = σ x
  rw [universalEval_algebraMap, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂_C]
  rfl

lemma map_universalEval_universalFrame {D : Type u} [CommRing D] [Algebra k D] (σ : R →ₐ[k] D) (g : GL (Fin r) D) :
    GeneralLinearGroup.map (universalEval σ g).toRingHom (universalFrame R r) = g := by
  ext i j
  rw [Matrix.GeneralLinearGroup.map_apply, coe_universalFrame]
  simp only [universalMatrix, Matrix.of_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [universalEval_algebraMap, MvPolynomial.eval₂_X]

variable (ρW : Matrix (Fin n) (Fin n) (MvPolynomial (GroupUnitVariables r) k))
  (Kmat : Matrix (Fin n) (Fin dl) (MvPolynomial (Fin r × Fin r) R))

lemma pluckerPoint_eq_universalEval {D : Type u} [CommRing D] [Algebra k D] (σ : R →ₐ[k] D) (g : GL (Fin r) D) (s : Fin dl ↪o Fin n) :
    pluckerPoint ρW Kmat σ g s = universalEval σ g (pluckerPoint ρW Kmat (universalBase k R r) (universalFrame R r) s) := by
  have h := pluckerPoint_map ρW Kmat (universalEval σ g) (universalBase k R r) (universalFrame R r)
  rw [universalEval_comp_universalBase, map_universalEval_universalFrame] at h
  exact congrFun h s

theorem exists_polynomial_pluckerPoint : ∃ (N' : ℕ) (κ : (Fin dl ↪o Fin n) → MvPolynomial (Fin r × Fin r) R),
    ∀ (D : Type u) [CommRing D] [Algebra k D] (σ : R →ₐ[k] D) (g : GL (Fin r) D) (s : Fin dl ↪o Fin n),
      (((GeneralLinearGroup.det g)⁻¹ : Dˣ) : D) ^ N' *
        MvPolynomial.eval₂ σ.toRingHom (fun ij => (g : Matrix (Fin r) (Fin r) D) ij.1 ij.2) (κ s) =
      pluckerPoint ρW Kmat σ g s := by
  obtain ⟨⟨b, hb⟩, hκ⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers (genericDet R r))
    (fun s => pluckerPoint ρW Kmat (universalBase k R r) (universalFrame R r) s)
  obtain ⟨N', rfl⟩ := (Submonoid.mem_powers_iff _ _).1 hb
  have hκ' : ∀ s, ∃ q : MvPolynomial (Fin r × Fin r) R,
      algebraMap _ (UniversalFrameRing R r) q =
        (genericDet R r ^ N') • pluckerPoint ρW Kmat (universalBase k R r) (universalFrame R r) s :=
    fun s => RingHom.mem_rangeS.1 (hκ s)
  choose κ hq using hκ'
  refine ⟨N', κ, fun D _ _ σ g s => ?_⟩
  have h1 := congrArg (universalEval σ g) (hq s)
  rw [Algebra.smul_def, map_mul, map_pow, map_pow, universalEval_algebraMap, universalEval_algebraMap,
    eval₂_genericDet, ← pluckerPoint_eq_universalEval] at h1
  rw [h1, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]

end

end

end Desingularization.FunctorialResolution.PluckerQuotient
