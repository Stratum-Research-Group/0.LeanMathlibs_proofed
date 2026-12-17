import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.LocalCoordinatesAtClosedPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.PuncturedSpectrumJacobson
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.JacobianMinorOfIndependence
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift

open MvPolynomial

universe u

variable (p : ℕ) [hp : Fact p.Prime]

theorem memSqOfDerivativesMemAtClosedPoint_of_existsLocalCoordinates (hL : ExistsLocalCoordinatesAtClosedPoint.{u} p) : MemSqOfDerivativesMemAtClosedPoint.{u} p := by
  intro Λ κ _ _ _ _ red e m s t φ hB D hD N Q hQ f hf hdf
  classical
  obtain ⟨x, h, hxQ, hhQ, hgen, hdet⟩ := hL Λ κ red e m s t φ hB D hD N Q hQ
  have hQp : Q.IsPrime := hQ.1
  let Dt : Fin m → Derivation ℤ Λ Λ := fun i => D (Fin.natAdd e i)
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hgen f hf)
  let π := Ideal.Quotient.mk Q
  let Mb : Matrix (Fin (m + N)) (Fin (m + N)) (MvPolynomial (Fin N) Λ ⧸ Q) :=
    fun j i => π (derivativeRow Dt (x i) j)
  have hdetb : Mb.det ≠ 0 := by
    have h0 : π (jacobianMinor Dt x id) = Mb.det := by
      rw [jacobianMinor, RingHom.map_det]; rfl
    rw [← h0]; exact fun h0 => hdet (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  have hv : Mb.mulVec (fun i => π (a i)) = 0 := by
    funext j
    have h1 : derivativeRowDerivation Dt j (h * f) ∈ Q := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine Q.add_mem (Q.mul_mem_left _ ?_) (Q.mul_mem_right _ hf)
      rw [derivativeRowDerivation_apply]; exact hdf j
    rw [← ha, map_sum] at h1
    have h2 : ∑ i, a i * derivativeRow Dt (x i) j ∈ Q := by
      have e2 : ∑ i, a i * derivativeRow Dt (x i) j =
          ∑ i, derivativeRowDerivation Dt j (a i • x i) - ∑ i, x i * derivativeRowDerivation Dt j (a i) := by
        rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; simp only [derivativeRowDerivation_apply]
      rw [e2]; exact Q.sub_mem h1 (Q.sum_mem fun i _ => Q.mul_mem_right _ (hxQ i))
    have h3 : π (∑ i, a i * derivativeRow Dt (x i) j) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 h2
    rw [map_sum] at h3
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Mb]
    rw [← h3]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, mul_comm]
  have hz := Matrix.eq_zero_of_mulVec_eq_zero hdetb hv
  have haQ : ∀ i, a i ∈ Q := fun i => Ideal.Quotient.eq_zero_iff_mem.1 (congrFun hz i)
  refine ⟨h, hhQ, ?_⟩
  rw [← ha, pow_two]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (haQ i) (hxQ i)

theorem independentAtClosedPointOfIndependent_of_indepAtSpreads (h1 : InvertPJacobsonAndDimLeOne.{u} p) (hS : IndepAtSpreadsToSpecializations.{u} p) : IndependentAtClosedPointOfIndependent.{u} p := by
  intro Λ κ _ _ _ _ red e m s t φ hB N c Q hQ hpQ G hGQ hInd
  obtain ⟨g, hgQ, hg⟩ := hS Λ κ red e m s t φ hB N c Q hQ hpQ G hGQ hInd
  have hJ := (h1 Λ κ red e m s t φ hB N).1 Q hQ hpQ
  have hg' : g ∉ sInf {Q' | Q ≤ Q' ∧ IsClosedPointInvertP p Q'} := hJ ▸ hgQ
  rw [Ideal.mem_sInf] at hg'
  push Not at hg'
  obtain ⟨Q', ⟨hle, hcl⟩, hgQ'⟩ := hg'
  exact ⟨Q', hle, hcl, hg Q' hcl.1 hle hgQ'⟩

theorem existsJacobianMinorNotMemOfPNotMem_of_puncturedSpectrumJacobson (hJ : PuncturedSpectrumJacobson.{u}) (hL : ExistsLocalCoordinatesAtClosedPoint.{u} p) (hS : IndepAtSpreadsToSpecializations.{u} p) :
    ExistsJacobianMinorNotMemOfPNotMem.{u} p :=
  existsJacobianMinorNotMemOfPNotMem_of_memSq_of_independent p (memSqOfDerivativesMemAtClosedPoint_of_existsLocalCoordinates p hL) (independentAtClosedPointOfIndependent_of_indepAtSpreads p (invertPJacobsonAndDimLeOne_of_puncturedSpectrumJacobson p hJ) hS)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
