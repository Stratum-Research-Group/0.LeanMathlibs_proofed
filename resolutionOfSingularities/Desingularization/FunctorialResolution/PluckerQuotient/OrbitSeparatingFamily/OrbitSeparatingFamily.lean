import Desingularization.FunctorialResolution.PluckerQuotient.EquivariantColumnSpans
import Desingularization.FunctorialResolution.PluckerQuotient.FrameCoordinates
universe u

namespace Desingularization.FunctorialResolution.PluckerQuotient

open Matrix Desingularization.FunctorialResolution.PluckerCoordinates Desingularization.FunctorialResolution.OrbitSeparation Desingularization.FunctorialResolution.GroupoidSmoothness

noncomputable section

structure OrbitSeparatingFamily (k R : Type u) [Field k] [CommRing R] [IsDomain R] [Algebra k R] (r : ℕ) (e' : Fin r → ℕ)
    (I : Ideal (FrameGroupoidRing k R r)) (f₀ : R) where
  baseUnitElement : R
  ambientDim : ℕ
  rank : ℕ
  detExponent : ℕ
  representation : Matrix (Fin ambientDim) (Fin ambientDim) (MvPolynomial (GroupUnitVariables r) k)
  kernelMatrix : Matrix (Fin ambientDim) (Fin rank) (MvPolynomial (Fin r × Fin r) R)
  baseUnitElement_ne_zero : baseUnitElement ≠ 0
  dvd_baseUnitElement : f₀ ∣ baseUnitElement
  isDiagonalPreservingRepresentation : IsDiagonalPreservingRepresentation representation
  hasLeftInverse : HasLeftInverse kernelMatrix detExponent baseUnitElement k
  columnSpan_eq_iff_exists_arrow : ∀ (D : Type u) [CommRing D] [Algebra k D] (σ σ' : R →ₐ[k] D) (g g' : GL (Fin r) D),
    IsUnit (σ baseUnitElement) → IsUnit (σ' baseUnitElement) →
    (OrbitSeparation.columnSpan (evaluateTwisted kernelMatrix detExponent σ g) = OrbitSeparation.columnSpan (evaluateTwisted kernelMatrix detExponent σ' g') ↔
      ∃ x : FrameGroupoidRing k R r →ₐ[k] D, IsPointOf (separablePart k R r I) x.toRingHom ∧ pointSource x.toRingHom = σ.toRingHom ∧
        pointTarget x.toRingHom = σ'.toRingHom ∧ pointMatrix x.toRingHom = ((g' * g⁻¹ : GL (Fin r) D) : Matrix _ _ D))
  isColumnSpanEquivariant : IsColumnSpanEquivariant representation kernelMatrix detExponent baseUnitElement
  columnSpan_weightTorus_mul : ∀ (D : Type u) [CommRing D] [Algebra k D] (σ : R →ₐ[k] D) (g g' : GL (Fin r) D) (u : Dˣ), IsUnit (σ baseUnitElement) →
    (g' : Matrix (Fin r) (Fin r) D) = Matrix.diagonal (fun i => (u : D) ^ e' i) * g →
    OrbitSeparation.columnSpan (evaluateTwisted kernelMatrix detExponent σ g') = (OrbitSeparation.columnSpan (evaluateTwisted kernelMatrix detExponent σ g)).map (evaluateRepresentation representation 1 u).mulVecLin

namespace OrbitSeparatingFamily

variable {k R : Type u} [Field k] [CommRing R] [IsDomain R] [Algebra k R] {r : ℕ} {e' : Fin r → ℕ}
  {I : Ideal (FrameGroupoidRing k R r)} {f₀ : R} (d : OrbitSeparatingFamily k R r e' I f₀)

def pivotMinor : Fin d.rank ↪o Fin d.ambientDim := (exists_rowMinor_ne_zero d.hasLeftInverse d.baseUnitElement_ne_zero).choose

lemma pivotMinor_ne_zero : rowMinor (kernelAtIdentity d.kernelMatrix) d.pivotMinor ≠ 0 := (exists_rowMinor_ne_zero d.hasLeftInverse d.baseUnitElement_ne_zero).choose_spec

def pluckerDetExponent : ℕ := (exists_polynomial_pluckerPoint (k := k) d.representation d.kernelMatrix).choose

def sortedPluckerPolynomial : (Fin d.rank ↪o Fin d.ambientDim) → MvPolynomial (Fin r × Fin r) R :=
  (exists_polynomial_pluckerPoint (k := k) d.representation d.kernelMatrix).choose_spec.choose

lemma eval_sortedPluckerPolynomial (D : Type u) [CommRing D] [Algebra k D] (σ : R →ₐ[k] D) (g : GL (Fin r) D) (s : Fin d.rank ↪o Fin d.ambientDim) :
    (((GeneralLinearGroup.det g)⁻¹ : Dˣ) : D) ^ d.pluckerDetExponent *
      MvPolynomial.eval₂ σ.toRingHom (fun ij => (g : Matrix (Fin r) (Fin r) D) ij.1 ij.2) (d.sortedPluckerPolynomial s) =
    pluckerPoint d.representation d.kernelMatrix σ g s :=
  (exists_polynomial_pluckerPoint (k := k) d.representation d.kernelMatrix).choose_spec.choose_spec D σ g s

abbrev pluckerDim : ℕ := Fintype.card (Fin d.rank ↪o Fin d.ambientDim)

def pluckerPolynomial : Fin d.pluckerDim → MvPolynomial (Fin r × Fin r) R := fun i => d.sortedPluckerPolynomial (sortedIndexEquiv d.rank d.ambientDim i)

def _root_.Desingularization.FunctorialResolution.PluckerQuotient.OrbitSeparatingFamily.pluckerRepresentation : Matrix (Fin d.pluckerDim) (Fin d.pluckerDim) (MvPolynomial (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.GeneralLinearVariables r) k) := _root_.Desingularization.FunctorialResolution.PluckerQuotient.pluckerRepresentation d.representation e' d.pivotMinor

def pluckerUnitElement : R := d.baseUnitElement * rowMinor (kernelAtIdentity d.kernelMatrix) d.pivotMinor

lemma pluckerUnitElement_ne_zero : d.pluckerUnitElement ≠ 0 := mul_ne_zero d.baseUnitElement_ne_zero d.pivotMinor_ne_zero

lemma coordinateEval_eq_pluckerPoint {D : Type u} [CommRing D] [Algebra k D] (σ : R →ₐ[k] D) (g : GL (Fin r) D) :
    _root_.Desingularization.FunctorialResolution.GroupoidQuotient.invariantEval d.pluckerPolynomial d.pluckerDetExponent σ g = fun i => pluckerPoint d.representation d.kernelMatrix σ g (sortedIndexEquiv d.rank d.ambientDim i) := by
  funext i
  exact d.eval_sortedPluckerPolynomial D σ g _

variable {D : Type u} [CommRing D] [Algebra k D] {f : R}

lemma isUnit_baseUnitElement (hff : d.pluckerUnitElement ∣ f) {σ : R →ₐ[k] D} (hf : IsUnit (σ f)) : IsUnit (σ d.baseUnitElement) :=
  isUnit_of_dvd_unit (map_dvd σ (dvd_trans (dvd_mul_right _ _) hff)) hf

lemma isUnit_pivotMinor (hff : d.pluckerUnitElement ∣ f) {σ : R →ₐ[k] D} (hf : IsUnit (σ f)) : IsUnit (σ (rowMinor (kernelAtIdentity d.kernelMatrix) d.pivotMinor)) :=
  isUnit_of_dvd_unit (map_dvd σ (dvd_trans (dvd_mul_left _ _) hff)) hf

lemma _root_.Desingularization.FunctorialResolution.PluckerQuotient.OrbitSeparatingFamily.isRepresentation_pluckerRepresentation : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.IsRepresentation d.pluckerRepresentation := PluckerQuotient.isRepresentation_pluckerRepresentation e' d.pivotMinor d.isDiagonalPreservingRepresentation

lemma pluckerMultiplier_one : pluckerMultiplier d.representation e' d.pivotMinor (1 : Dˣ) = 1 := by
  obtain ⟨h1, -, -⟩ := d.isDiagonalPreservingRepresentation D
  simp only [pluckerMultiplier, weightTorus_one, inv_one, h1, exteriorPowerMatrix_one, one_apply_eq]

lemma representationEval_mulVec (g₀ : GL (Fin r) D) (u v : Dˣ) (x : (Fin d.rank ↪o Fin d.ambientDim) → D) :
    (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.representationEval d.pluckerRepresentation g₀ u v).mulVec (fun i => x (sortedIndexEquiv d.rank d.ambientDim i)) =
      fun i => ((v : D) * pluckerMultiplier d.representation e' d.pivotMinor u) * (exteriorPowerMatrix d.rank (evaluateRepresentation d.representation g₀ u) *ᵥ x) (sortedIndexEquiv d.rank d.ambientDim i) := by
  rw [_root_.Desingularization.FunctorialResolution.PluckerQuotient.OrbitSeparatingFamily.pluckerRepresentation, representationEval_pluckerRepresentation, pluckerMatrix, Matrix.smul_mulVec]
  rw [submatrix_mulVec_equiv]
  funext i
  simp [Function.comp_def]

lemma coordinateEval_mul_inv (σ : R →ₐ[k] D) (g g₀ : GL (Fin r) D) :
    _root_.Desingularization.FunctorialResolution.GroupoidQuotient.invariantEval d.pluckerPolynomial d.pluckerDetExponent σ (g * g₀⁻¹) = (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.representationEval d.pluckerRepresentation g₀ 1 1).mulVec (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.invariantEval d.pluckerPolynomial d.pluckerDetExponent σ g) := by
  rw [coordinateEval_eq_pluckerPoint, coordinateEval_eq_pluckerPoint, representationEval_mulVec, pluckerPoint_mul_inv d.isDiagonalPreservingRepresentation, pluckerMultiplier_one, Units.val_one]
  simp only [one_mul]

lemma coordinateEval_weightTorus (hff : d.pluckerUnitElement ∣ f) (σ : R →ₐ[k] D) (g g' : GL (Fin r) D) (u : Dˣ) (hf : IsUnit (σ f))
    (hg : (g' : Matrix (Fin r) (Fin r) D) = Matrix.diagonal (fun i => (u : D) ^ e' i) * g) :
    _root_.Desingularization.FunctorialResolution.GroupoidQuotient.invariantEval d.pluckerPolynomial d.pluckerDetExponent σ g' = fun i => ((u ^ (0 : ℤ) : Dˣ) : D) * (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.representationEval d.pluckerRepresentation 1 u 1).mulVec (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.invariantEval d.pluckerPolynomial d.pluckerDetExponent σ g) i := by
  have hg' : g' = weightTorus e' u * g := by
    apply Units.ext
    rw [hg, Units.val_mul, coe_weightTorus]
  rw [coordinateEval_eq_pluckerPoint, coordinateEval_eq_pluckerPoint, representationEval_mulVec, hg', pluckerPoint_weightTorus_mul d.isDiagonalPreservingRepresentation d.hasLeftInverse d.isColumnSpanEquivariant e' d.columnSpan_weightTorus_mul d.pivotMinor σ (d.isUnit_baseUnitElement hff hf)
    (d.isUnit_pivotMinor hff hf)]
  funext i
  simp [Pi.smul_apply, smul_eq_mul]

lemma exists_arrow_of_coordinateEval_proportional (hff : d.pluckerUnitElement ∣ f) (σ σ' : R →ₐ[k] D) (g g' : GL (Fin r) D) (l l' : Dˣ)
    (hf : IsUnit (σ f)) (hf' : IsUnit (σ' f))
    (h : (fun i => (l : D) * _root_.Desingularization.FunctorialResolution.GroupoidQuotient.invariantEval d.pluckerPolynomial d.pluckerDetExponent σ g i) = fun i => (l' : D) * _root_.Desingularization.FunctorialResolution.GroupoidQuotient.invariantEval d.pluckerPolynomial d.pluckerDetExponent σ' g' i) :
    ∃ x : FrameGroupoidRing k R r →ₐ[k] D, IsPointOf (separablePart k R r I) x.toRingHom ∧ pointSource x.toRingHom = σ.toRingHom ∧
      pointTarget x.toRingHom = σ'.toRingHom ∧ pointMatrix x.toRingHom = ((g' * g⁻¹ : GL (Fin r) D) : Matrix _ _ D) := by
  refine exists_arrow_of_pluckerPoint_proportional d.isDiagonalPreservingRepresentation d.hasLeftInverse d.isColumnSpanEquivariant d.columnSpan_eq_iff_exists_arrow σ σ' g g' l l' (d.isUnit_baseUnitElement hff hf) (d.isUnit_baseUnitElement hff hf') fun s => ?_
  have := congrFun h ((sortedIndexEquiv d.rank d.ambientDim).symm s)
  simpa [coordinateEval_eq_pluckerPoint] using this

lemma coordinateEval_proportional_of_arrow (hff : d.pluckerUnitElement ∣ f) (σ σ' : R →ₐ[k] D) (g g' : GL (Fin r) D) (x : FrameGroupoidRing k R r →ₐ[k] D)
    (hf : IsUnit (σ f)) (hf' : IsUnit (σ' f)) (hx : IsPointOf (separablePart k R r I) x.toRingHom) (hs : pointSource x.toRingHom = σ.toRingHom)
    (ht : pointTarget x.toRingHom = σ'.toRingHom) (hm : pointMatrix x.toRingHom = ((g' * g⁻¹ : GL (Fin r) D) : Matrix _ _ D)) :
    ∃ lam : Dˣ, _root_.Desingularization.FunctorialResolution.GroupoidQuotient.invariantEval d.pluckerPolynomial d.pluckerDetExponent σ' g' = fun i => (lam : D) * _root_.Desingularization.FunctorialResolution.GroupoidQuotient.invariantEval d.pluckerPolynomial d.pluckerDetExponent σ g i := by
  obtain ⟨c, hc⟩ := pluckerPoint_proportional_of_columnSpan_eq d.isDiagonalPreservingRepresentation d.hasLeftInverse d.isColumnSpanEquivariant σ σ' g g' (d.isUnit_baseUnitElement hff hf) (d.isUnit_baseUnitElement hff hf')
    ((d.columnSpan_eq_iff_exists_arrow D σ σ' g g' (d.isUnit_baseUnitElement hff hf) (d.isUnit_baseUnitElement hff hf')).2 ⟨x, hx, hs, ht, hm⟩)
  exact ⟨c, by rw [coordinateEval_eq_pluckerPoint, coordinateEval_eq_pluckerPoint]; funext i; exact hc _⟩

end OrbitSeparatingFamily

end

end Desingularization.FunctorialResolution.PluckerQuotient
