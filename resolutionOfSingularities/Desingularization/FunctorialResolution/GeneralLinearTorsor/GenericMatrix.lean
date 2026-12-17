import Desingularization.FunctorialResolution.GroupoidQuotient.FlatOrbitMapHypothesis
universe u

namespace Desingularization.FunctorialResolution.GeneralLinearTorsor

open MvPolynomial

noncomputable section

abbrev MatrixPolynomialRing (R : Type u) [CommRing R] (r : ℕ) := MvPolynomial (Option (Fin r × Fin r)) R

abbrev genericMatrix (R : Type u) [CommRing R] (r : ℕ) : Matrix (Fin r) (Fin r) (MatrixPolynomialRing R r) :=
  Matrix.of fun i j => X (some (i, j))

abbrev denominator (R : Type u) [CommRing R] (r : ℕ) (f : R) : MatrixPolynomialRing R r := X none * (genericMatrix R r).det * C f

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] {r : ℕ} {f : R}
variable {D : Type u} [CommRing D] [Algebra k D]

def tripleValues (G : Matrix (Fin r) (Fin r) D) (l : D) : Option (Fin r × Fin r) → D :=
  fun o => o.elim l (fun ij => G ij.1 ij.2)

def evalTriple (σ : R →ₐ[k] D) (G : Matrix (Fin r) (Fin r) D) (l : D) : MatrixPolynomialRing R r →ₐ[k] D :=
  { eval₂Hom σ.toRingHom (tripleValues G l) with
    commutes' := fun a => by simp [MvPolynomial.algebraMap_apply] }

lemma evalTriple_apply (σ : R →ₐ[k] D) (G : Matrix (Fin r) (Fin r) D) (l : D) (p : MatrixPolynomialRing R r) :
    evalTriple σ G l p = eval₂ σ.toRingHom (tripleValues G l) p := rfl

lemma evalTriple_denominator (σ : R →ₐ[k] D) (G : Matrix (Fin r) (Fin r) D) (l : D) :
    evalTriple σ G l (denominator R r f) = l * G.det * σ f := by
  have hdet : eval₂ σ.toRingHom (tripleValues G l) (genericMatrix R r).det = G.det := by
    rw [← MvPolynomial.coe_eval₂Hom, RingHom.map_det]
    congr 1
    ext i j
    simp [genericMatrix, tripleValues]
  show eval₂ σ.toRingHom (tripleValues G l) (X none * (genericMatrix R r).det * C f) = _
  rw [eval₂_mul, eval₂_mul, hdet, eval₂_X, eval₂_C]
  rfl

abbrev polynomialInclusion : MatrixPolynomialRing R r →ₐ[k] _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f := IsScalarTower.toAlgHom k _ _

def liftTriple (σ : R →ₐ[k] D) (G : Matrix (Fin r) (Fin r) D) (l : D) (h : IsUnit (l * G.det * σ f)) :
    _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D :=
  IsLocalization.Away.liftAlgHom (denominator R r f) (f := evalTriple σ G l) (by rw [evalTriple_denominator]; exact h)

lemma liftTriple_comp_polynomialInclusion (σ : R →ₐ[k] D) (G : Matrix (Fin r) (Fin r) D) (l : D) (h : IsUnit (l * G.det * σ f)) :
    (liftTriple σ G l h).comp (polynomialInclusion (k := k) (f := f)) = evalTriple σ G l := by
  refine AlgHom.ext fun p => ?_
  exact IsLocalization.Away.lift_eq _
    (by show IsUnit (evalTriple σ G l (denominator R r f)); rw [evalTriple_denominator]; exact h) p

@[simp] lemma liftTriple_algebraMap (σ : R →ₐ[k] D) (G : Matrix (Fin r) (Fin r) D) (l : D) (h : IsUnit (l * G.det * σ f))
    (p : MatrixPolynomialRing R r) : liftTriple σ G l h (algebraMap (MatrixPolynomialRing R r) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) p) = eval₂ σ.toRingHom (tripleValues G l) p := by
  exact DFunLike.congr_fun (liftTriple_comp_polynomialInclusion σ G l h) p

def pointBase (y : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D) : R →ₐ[k] D := (y.comp polynomialInclusion).comp (IsScalarTower.toAlgHom k R (MatrixPolynomialRing R r))

def pointMatrix (y : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D) : Matrix (Fin r) (Fin r) D :=
  fun i j => y (algebraMap (MatrixPolynomialRing R r) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) (X (some (i, j))))

def pointScalar (y : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D) : D := y (algebraMap (MatrixPolynomialRing R r) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f) (X none))

lemma comp_polynomialInclusion (y : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D) : y.comp polynomialInclusion = evalTriple (pointBase y) (pointMatrix y) (pointScalar y) := by
  apply AlgHom.coe_ringHom_injective
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [pointBase, evalTriple_apply, MvPolynomial.algebraMap_eq]
  · intro o
    cases o with
    | none => simp [pointScalar, evalTriple_apply, tripleValues]
    | some ij => simp [pointMatrix, evalTriple_apply, tripleValues]

lemma isUnit_pointScalar_mul_det_mul (y : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D) : IsUnit (pointScalar y * (pointMatrix y).det * pointBase y f) := by
  have hu : IsUnit (y (algebraMap (MatrixPolynomialRing R r) (GroupoidQuotient.MatrixCoordinateLocalization R r f)
      (denominator R r f))) :=
    (IsLocalization.Away.algebraMap_isUnit (denominator R r f)).map y
  have e : y (algebraMap (MatrixPolynomialRing R r) (GroupoidQuotient.MatrixCoordinateLocalization R r f)
      (denominator R r f)) = evalTriple (pointBase y) (pointMatrix y) (pointScalar y) (denominator R r f) :=
    DFunLike.congr_fun (comp_polynomialInclusion y) _
  rw [e, evalTriple_denominator] at hu
  exact hu

lemma isUnit_det_pointMatrix (y : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D) : IsUnit (pointMatrix y).det := by
  exact (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp (isUnit_pointScalar_mul_det_mul y)).1).2

lemma isUnit_pointScalar (y : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D) : IsUnit (pointScalar y) := by
  exact (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp (isUnit_pointScalar_mul_det_mul y)).1).1

lemma isUnit_pointBase_apply (y : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D) : IsUnit (pointBase y f) := by
  exact (IsUnit.mul_iff.mp (isUnit_pointScalar_mul_det_mul y)).2

def pointGL (y : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D) : GL (Fin r) D := Matrix.nonsingInvUnit (pointMatrix y) (isUnit_det_pointMatrix y)

def pointScalarUnit (y : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D) : Dˣ := (isUnit_pointScalar y).unit

@[simp] lemma coe_pointGL (y : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D) : ((pointGL y : GL (Fin r) D) : Matrix (Fin r) (Fin r) D) = pointMatrix y := rfl

@[simp] lemma coe_pointScalarUnit (y : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D) : ((pointScalarUnit y : Dˣ) : D) = pointScalar y := rfl

theorem ext_point {y₁ y₂ : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D} (hσ : pointBase y₁ = pointBase y₂) (hG : pointMatrix y₁ = pointMatrix y₂) (hl : pointScalar y₁ = pointScalar y₂) :
    y₁ = y₂ := by
  have h : y₁.comp polynomialInclusion = y₂.comp polynomialInclusion := by
    rw [comp_polynomialInclusion, comp_polynomialInclusion, hσ, hG, hl]
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator R r f))
  exact RingHom.ext fun p => DFunLike.congr_fun h p

@[simp] lemma pointBase_liftTriple (σ : R →ₐ[k] D) (G : Matrix (Fin r) (Fin r) D) (l : D) (h : IsUnit (l * G.det * σ f)) :
    pointBase (liftTriple σ G l h) = σ := by
  ext a
  show ((liftTriple σ G l h).comp (polynomialInclusion (k := k) (f := f)))
    (algebraMap R (MatrixPolynomialRing R r) a) = σ a
  rw [liftTriple_comp_polynomialInclusion, evalTriple_apply, MvPolynomial.algebraMap_eq, eval₂_C]
  rfl

@[simp] lemma pointMatrix_liftTriple (σ : R →ₐ[k] D) (G : Matrix (Fin r) (Fin r) D) (l : D) (h : IsUnit (l * G.det * σ f)) :
    pointMatrix (liftTriple σ G l h) = G := by
  ext i j
  exact (liftTriple_algebraMap σ G l h _).trans (eval₂_X _ _ _)

@[simp] lemma pointScalar_liftTriple (σ : R →ₐ[k] D) (G : Matrix (Fin r) (Fin r) D) (l : D) (h : IsUnit (l * G.det * σ f)) :
    pointScalar (liftTriple σ G l h) = l := by
  exact (liftTriple_algebraMap σ G l h _).trans (eval₂_X _ _ _)

variable {D' : Type u} [CommRing D'] [Algebra k D']

@[simp] lemma pointBase_comp (Φ : D →ₐ[k] D') (y : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D) : pointBase (Φ.comp y) = Φ.comp (pointBase y) := rfl

@[simp] lemma pointMatrix_comp (Φ : D →ₐ[k] D') (y : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D) : pointMatrix (Φ.comp y) = (pointMatrix y).map Φ := rfl

@[simp] lemma pointScalar_comp (Φ : D →ₐ[k] D') (y : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D) : pointScalar (Φ.comp y) = Φ (pointScalar y) := rfl

lemma pointGL_comp (Φ : D →ₐ[k] D') (y : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D) :
    pointGL (Φ.comp y) = Matrix.GeneralLinearGroup.map Φ.toRingHom (pointGL y) := by
  ext i j
  rfl

lemma pointScalarUnit_comp (Φ : D →ₐ[k] D') (y : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D) :
    pointScalarUnit (Φ.comp y) = Units.map Φ.toRingHom.toMonoidHom (pointScalarUnit y) := by
  exact Units.ext rfl

theorem invariantCoordinate_eval {L : ℕ} (κ : Fin L → MvPolynomial (Fin r × Fin r) R) (N : ℕ) (y : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D)
    (i : Fin L) : y (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.orbitCoordinateValue f κ N i) = pointScalar y * _root_.Desingularization.FunctorialResolution.GroupoidQuotient.invariantEval κ N (pointBase y) (pointGL y) i := by
  have hy : ∀ p, y (algebraMap (MatrixPolynomialRing R r) (GroupoidQuotient.MatrixCoordinateLocalization R r f) p) =
      evalTriple (pointBase y) (pointMatrix y) (pointScalar y) p :=
    fun p => DFunLike.congr_fun (comp_polynomialInclusion y) p
  have hw : pointScalar y * (pointMatrix y).det * pointBase y f *
      y (IsLocalization.Away.invSelf (denominator R r f)) = 1 := by
    rw [← evalTriple_denominator, ← hy, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have he : (pointMatrix y).det * ((Matrix.GeneralLinearGroup.det (pointGL y))⁻¹ : Dˣ) = 1 :=
    Units.mul_inv (Matrix.GeneralLinearGroup.det (pointGL y))
  have key : pointScalar y * pointBase y f * y (IsLocalization.Away.invSelf (denominator R r f)) =
      ((Matrix.GeneralLinearGroup.det (pointGL y))⁻¹ : Dˣ) := by
    linear_combination (-(pointScalar y * pointBase y f * y (IsLocalization.Away.invSelf (denominator R r f)))) * he +
      ((Matrix.GeneralLinearGroup.det (pointGL y))⁻¹ : Dˣ).val * hw
  have h1 : y (algebraMap (MatrixPolynomialRing R r) (GroupoidQuotient.MatrixCoordinateLocalization R r f)
      (X none * rename some (κ i))) = pointScalar y *
        eval₂ (pointBase y).toRingHom (fun ij => ((pointGL y : GL (Fin r) D) : Matrix (Fin r) (Fin r) D) ij.1 ij.2) (κ i) := by
    rw [hy, evalTriple_apply, eval₂_mul, eval₂_X, eval₂_rename]
    rfl
  have h2 : y (algebraMap (MatrixPolynomialRing R r) (GroupoidQuotient.MatrixCoordinateLocalization R r f)
      (X none * C f)) = pointScalar y * pointBase y f := by
    rw [hy, evalTriple_apply, eval₂_mul, eval₂_X, eval₂_C]
    rfl
  show y (algebraMap (MatrixPolynomialRing R r) (GroupoidQuotient.MatrixCoordinateLocalization R r f)
      (X none * rename some (κ i)) *
      (algebraMap (MatrixPolynomialRing R r) (GroupoidQuotient.MatrixCoordinateLocalization R r f) (X none * C f) *
        IsLocalization.Away.invSelf (denominator R r f)) ^ N) = _
  rw [map_mul y, map_pow, h1, map_mul y, h2, key]
  unfold GroupoidQuotient.invariantEval
  ring

lemma glAction_isUnit (y : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D) (g₀ : GL (Fin r) D) (v : Dˣ) :
    IsUnit ((v : D) * pointScalar y * (pointMatrix y * ((g₀⁻¹ : GL (Fin r) D) : Matrix (Fin r) (Fin r) D)).det * pointBase y f) := by
  have h1 := isUnit_pointScalar_mul_det_mul y
  have h2 : IsUnit ((g₀⁻¹ : GL (Fin r) D) : Matrix (Fin r) (Fin r) D).det :=
    (Matrix.GeneralLinearGroup.det g₀⁻¹).isUnit
  have e : (v : D) * pointScalar y * (pointMatrix y * ((g₀⁻¹ : GL (Fin r) D) : Matrix (Fin r) (Fin r) D)).det *
      pointBase y f = (v : D) * (pointScalar y * (pointMatrix y).det * pointBase y f) *
      ((g₀⁻¹ : GL (Fin r) D) : Matrix (Fin r) (Fin r) D).det := by
    rw [Matrix.det_mul]
    ring
  rw [e]
  exact (v.isUnit.mul h1).mul h2

def glAction (y : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D) (g₀ : GL (Fin r) D) (v : Dˣ) : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D :=
  liftTriple (pointBase y) (pointMatrix y * ((g₀⁻¹ : GL (Fin r) D) : Matrix (Fin r) (Fin r) D)) ((v : D) * pointScalar y)
    (glAction_isUnit y g₀ v)

@[simp] lemma pointBase_glAction (y : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D) (g₀ : GL (Fin r) D) (v : Dˣ) : pointBase (glAction y g₀ v) = pointBase y := by
  exact pointBase_liftTriple _ _ _ _

@[simp] lemma pointMatrix_glAction (y : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D) (g₀ : GL (Fin r) D) (v : Dˣ) :
    pointMatrix (glAction y g₀ v) = pointMatrix y * ((g₀⁻¹ : GL (Fin r) D) : Matrix (Fin r) (Fin r) D) := by
  exact pointMatrix_liftTriple _ _ _ _

@[simp] lemma pointScalar_glAction (y : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D) (g₀ : GL (Fin r) D) (v : Dˣ) :
    pointScalar (glAction y g₀ v) = (v : D) * pointScalar y := by
  exact pointScalar_liftTriple _ _ _ _

lemma pointGL_glAction (y : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D) (g₀ : GL (Fin r) D) (v : Dˣ) : pointGL (glAction y g₀ v) = pointGL y * g₀⁻¹ := by
  exact Units.ext (by simp only [coe_pointGL, pointMatrix_glAction, Units.val_mul])

lemma glAction_glAction (y : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D) (g₁ g₂ : GL (Fin r) D) (v₁ v₂ : Dˣ) :
    glAction (glAction y g₁ v₁) g₂ v₂ = glAction y (g₂ * g₁) (v₂ * v₁) := by
  apply ext_point
  · simp only [pointBase_glAction]
  · simp only [pointMatrix_glAction, mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
  · simp only [pointScalar_glAction, Units.val_mul, mul_assoc]

lemma glAction_one (y : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D) : glAction y 1 1 = y := by
  apply ext_point
  · simp only [pointBase_glAction]
  · simp only [pointMatrix_glAction, inv_one, Units.val_one, Matrix.mul_one]
  · simp only [pointScalar_glAction, Units.val_one, one_mul]

lemma comp_glAction (Φ : D →ₐ[k] D') (y : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D) (g₀ : GL (Fin r) D) (v : Dˣ) :
    Φ.comp (glAction y g₀ v) = glAction (Φ.comp y) (Matrix.GeneralLinearGroup.map Φ.toRingHom g₀)
      (Units.map Φ.toRingHom.toMonoidHom v) := by
  apply ext_point
  · simp only [pointBase_comp, pointBase_glAction]
  · rw [pointMatrix_comp, pointMatrix_glAction, pointMatrix_glAction, pointMatrix_comp, ← map_inv]
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
    rfl
  · simp only [pointScalar_comp, pointScalar_glAction, map_mul, Units.coe_map]
    rfl

theorem glAction_invariantCoordinate {L N : ℕ} {κ : Fin L → MvPolynomial (Fin r × Fin r) R}
    {ρ : Matrix (Fin L) (Fin L) (MvPolynomial (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.GeneralLinearVariables r) k)} (hrep : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.IsRepresentation ρ)
    (heq : ∀ (D : Type u) [CommRing D] [Algebra k D] (σ : R →ₐ[k] D) (g g₀ : GL (Fin r) D), IsUnit (σ f) →
      _root_.Desingularization.FunctorialResolution.GroupoidQuotient.invariantEval κ N σ (g * g₀⁻¹) = (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.representationEval ρ g₀ 1 1).mulVec (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.invariantEval κ N σ g))
    (y : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D) (g₀ : GL (Fin r) D) (v : Dˣ) (i : Fin L) :
    glAction y g₀ v (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.orbitCoordinateValue f κ N i) = ∑ j, _root_.Desingularization.FunctorialResolution.GroupoidQuotient.representationEval ρ g₀ 1 v i j * y (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.orbitCoordinateValue f κ N j) := by
  have hD := hrep D
  have hv : GroupoidQuotient.representationEval ρ g₀ 1 v =
      (v : D) • GroupoidQuotient.representationEval ρ g₀ 1 1 := by
    have hm := hD.1 g₀ 1 1 1 1 v
    simp only [mul_one, one_mul] at hm
    rw [hm, hD.2.1 v, Matrix.mul_smul, Matrix.mul_one]
  have hg := heq D (pointBase y) (pointGL y) g₀ (isUnit_pointBase_apply y)
  have h0 := invariantCoordinate_eval κ N (glAction y g₀ v) i
  rw [pointScalar_glAction, pointBase_glAction, pointGL_glAction, hg] at h0
  simp only [h0, invariantCoordinate_eval κ N y, hv, Matrix.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end

end Desingularization.FunctorialResolution.GeneralLinearTorsor
