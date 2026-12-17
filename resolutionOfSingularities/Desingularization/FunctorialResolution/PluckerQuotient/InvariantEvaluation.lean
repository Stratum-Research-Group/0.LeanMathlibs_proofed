import Desingularization.FunctorialResolution.PluckerQuotient.OrbitSeparatingFamily.OrbitSeparatingFamily
import Desingularization.FunctorialResolution.PluckerQuotient.QuotientRing
universe u

namespace Desingularization.FunctorialResolution.PluckerQuotient

open Matrix Desingularization.FunctorialResolution.PluckerCoordinates Desingularization.FunctorialResolution.OrbitSeparation Desingularization.FunctorialResolution.GroupoidSmoothness
open scoped TensorProduct

noncomputable section

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] {r : ℕ}

lemma invariantEval_map {L : ℕ} (κ : Fin L → MvPolynomial (Fin r × Fin r) R) (N : ℕ) {D₁ D₂ : Type u} [CommRing D₁]
    [Algebra k D₁] [CommRing D₂] [Algebra k D₂] (φ : D₁ →ₐ[k] D₂) (σ : R →ₐ[k] D₁) (g : GL (Fin r) D₁) :
    (fun i => φ (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.invariantEval κ N σ g i)) = _root_.Desingularization.FunctorialResolution.GroupoidQuotient.invariantEval κ N (φ.comp σ) (GeneralLinearGroup.map φ.toRingHom g) := by
  funext i
  simp only [_root_.Desingularization.FunctorialResolution.GroupoidQuotient.invariantEval.eq_1, map_mul, map_pow]
  congr 1
  · congr 1
    rw [Matrix.GeneralLinearGroup.map_det]
    simp
  · change φ.toRingHom (MvPolynomial.eval₂ _ _ _) = _
    rw [MvPolynomial.eval₂_comp_left]
    congr 1

lemma orbitEval_comp {f : R} {D₁ D₂ : Type u} [CommRing D₁] [Algebra k D₁] [CommRing D₂] [Algebra k D₂]
    (φ : D₁ →ₐ[k] D₂) (σ : R →ₐ[k] D₁) (g : GL (Fin r) D₁) (l : D₁ˣ) (hf : IsUnit (σ f)) :
    φ.comp (frameEval f σ g l hf) = frameEval f (φ.comp σ) (GeneralLinearGroup.map φ.toRingHom g)
      (Units.map φ.toRingHom.toMonoidHom l) (show IsUnit ((φ.comp σ) f) from hf.map φ) := by
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (frameDenominator R r f))
  refine RingHom.ext fun p => ?_
  simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, AlgHom.comp_apply, frameEval_algebraMap]
  change φ.toRingHom (MvPolynomial.eval₂ σ.toRingHom _ p) = _
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  funext o
  cases o <;> simp [frameAssignment.eq_1]

lemma isUnit_of_isUnit_mk_of_sq_eq_bot {B : Type*} [CommRing B] {J : Ideal B} (hJ : J ^ 2 = ⊥) {b : B}
    (h : IsUnit (Ideal.Quotient.mk J b)) : IsUnit b := by
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (h.unit⁻¹ : (B ⧸ J)ˣ).1
  have hbc : b * c - 1 ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hc, map_one]
    simp
  have hsq : (b * c - 1) * (b * c - 1) = 0 := by
    have : (b * c - 1) * (b * c - 1) ∈ J ^ 2 := by
      rw [pow_two]; exact Ideal.mul_mem_mul hbc hbc
    rwa [hJ, Ideal.mem_bot] at this
  have h1 : b * (c * (1 - (b * c - 1))) = 1 := by linear_combination -hsq
  exact ⟨⟨b, c * (1 - (b * c - 1)), h1, by rw [mul_comm]; exact h1⟩, rfl⟩

lemma sourceHom_algebraMap (c : k) : sourceMap k R r (algebraMap k R c) = targetMap k R r (algebraMap k R c) := by
  show (algebraMap (MvPolynomial (Fin r × Fin r) (TensorProduct k R R)) (FrameGroupoidRing k R r)) (MvPolynomial.C (Algebra.TensorProduct.includeLeftRingHom (algebraMap k R c))) =
    (algebraMap (MvPolynomial (Fin r × Fin r) (TensorProduct k R R)) (FrameGroupoidRing k R r)) (MvPolynomial.C (Algebra.TensorProduct.includeRight (algebraMap k R c)))
  congr 2
  rw [Algebra.TensorProduct.includeLeftRingHom_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.algebraMap_eq_smul_one (A := R) c, TensorProduct.smul_tmul]

lemma algebraMap_pairCoordinateRing (c : k) : algebraMap k (FrameGroupoidRing k R r) c = sourceMap k R r (algebraMap k R c) := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin r × Fin r) (TensorProduct k R R)) (FrameGroupoidRing k R r)]
  show _ = (algebraMap (MvPolynomial (Fin r × Fin r) (TensorProduct k R R)) (FrameGroupoidRing k R r)) (MvPolynomial.C (Algebra.TensorProduct.includeLeftRingHom (algebraMap k R c)))
  congr 1

lemma isUnit_det_genericMatrix : IsUnit (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.genericMatrix k R r).det := by
  change IsUnit ((algebraMap (MvPolynomial (Fin r × Fin r) (TensorProduct k R R)) (FrameGroupoidRing k R r)).mapMatrix
    (genericMatrixPolynomial k R r)).det
  rw [← RingHom.map_det]
  exact IsLocalization.Away.algebraMap_isUnit _

namespace OrbitSeparatingFamily

variable [IsDomain R] {e' : Fin r → ℕ} {I : Ideal (FrameGroupoidRing k R r)} {f₀ : R} (d : OrbitSeparatingFamily k R r e' I f₀)

lemma invariantEval_unimodular {f : R} (hff : d.pluckerUnitElement ∣ f) {D : Type u} [CommRing D] [Algebra k D] {σ : R →ₐ[k] D}
    (hf : IsUnit (σ f)) (g : GL (Fin r) D) : ∃ b : Fin d.pluckerDim → D, ∑ i, b i * _root_.Desingularization.FunctorialResolution.GroupoidQuotient.invariantEval d.pluckerPolynomial d.pluckerDetExponent σ g i = 1 := by
  have hbase := d.isUnit_baseUnitElement hff hf
  obtain ⟨B, hB⟩ := exists_left_inverse_translatedKernel d.isDiagonalPreservingRepresentation d.hasLeftInverse σ hbase g
  obtain ⟨b, hb⟩ := exists_sorted_rowMinor_combination_eq_one ⟨B, hB⟩
  refine ⟨fun i => b (sortedIndexEquiv d.rank d.ambientDim i), ?_⟩
  rw [d.coordinateEval_eq_pluckerPoint σ g]
  rw [← hb, ← (sortedIndexEquiv d.rank d.ambientDim).sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [pluckerPoint.eq_1, pluckerVector.eq_1, translatedKernel.eq_1]

end OrbitSeparatingFamily

end

end Desingularization.FunctorialResolution.PluckerQuotient
