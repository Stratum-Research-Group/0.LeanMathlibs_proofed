import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.RegularSequence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.Unramified.LocalStructure
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.QuasiFiniteCoordinates
section
open scoped TensorProduct

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.isAlgebraic_of_quasiFinite (R D : Type*) [CommRing R] [IsDomain R] [CommRing D] [Algebra R D]
    [Algebra.QuasiFinite R D] : Algebra.IsAlgebraic R D := by
  classical
  haveI : Module.Finite (FractionRing R) (FractionRing R ⊗[R] D) := Module.Finite.of_quasiFinite
  refine ⟨fun d => ?_⟩
  have hi : IsIntegral (FractionRing R) ((1 : FractionRing R) ⊗ₜ[R] d) :=
    Algebra.IsIntegral.isIntegral _
  have ha : IsAlgebraic R ((1 : FractionRing R) ⊗ₜ[R] d) :=
    (IsFractionRing.isAlgebraic_iff R (FractionRing R) (FractionRing R ⊗[R] D)).mpr hi.isAlgebraic
  obtain ⟨P, hP0, hP⟩ := ha
  have h1 : (TensorProduct.mk R (FractionRing R) D 1) (Polynomial.aeval d P) =
      (TensorProduct.mk R (FractionRing R) D 1) 0 := by
    rw [map_zero, ← hP]
    have := Polynomial.aeval_algHom_apply
      (Algebra.TensorProduct.includeRight : D →ₐ[R] FractionRing R ⊗[R] D) d P
    exact this.symm
  have hloc : IsLocalizedModule (nonZeroDivisors R) (TensorProduct.mk R (FractionRing R) D 1) :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors R) (FractionRing R) _).mpr
      (TensorProduct.isBaseChange R D (FractionRing R))
  obtain ⟨c, hc⟩ := hloc.exists_of_eq h1
  refine ⟨Polynomial.C (c : R) * P,
    mul_ne_zero (Polynomial.C_ne_zero.mpr (nonZeroDivisors.coe_ne_zero c)) hP0, ?_⟩
  rw [map_mul, Polynomial.aeval_C, ← Algebra.smul_def]
  rw [smul_zero] at hc
  exact hc

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.quasiFinite_coordinates {n : ℕ} {T : Type*} [CommRing T] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n T) :
    @Algebra.QuasiFinite (MvPolynomial (Fin n) ℤ) T _ _ C.τ.toAlgebra := by
  letI : Algebra (MvPolynomial (Fin n) ℤ) T := C.τ.toAlgebra
  haveI : Algebra.EssFiniteType (MvPolynomial (Fin n) ℤ) T := C.eft
  haveI : Algebra.FormallyEtale (MvPolynomial (Fin n) ℤ) T := C.etale
  infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.exists_nonzero_poly_mul_mem_span_equation {Λ : Type*} [CommRing Λ] (M : Submonoid ℤ) [IsLocalization M Λ] {n : ℕ} {T : Type*}
    [CommRing T] [Algebra Λ T] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n T) (hft : (algebraMap Λ T).FiniteType) (p : ℕ) [Fact p.Prime]
    (r : Ideal T) [r.IsPrime] (hx : (∏ i, C.coord i ^ C.α i) ∈ r) :
    ∃ c : MvPolynomial (Fin n) ℤ, c ≠ 0 ∧ ∃ m ∉ r, m * C.τ c ∈ Ideal.span {C.equation p} := by
  letI : Algebra (MvPolynomial (Fin n) ℤ) T := C.τ.toAlgebra
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.quasiFinite_coordinates C
  obtain ⟨P, hP0, hP⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.isAlgebraic_of_quasiFinite (MvPolynomial (Fin n) ℤ) T).isAlgebraic (C.equation p)
  suffices H : ∀ k : ℕ, ∀ P : Polynomial (MvPolynomial (Fin n) ℤ), P.natDegree < k → P ≠ 0 →
      (∃ m ∉ r, m * Polynomial.aeval (C.equation p) P = 0) →
      ∃ c : MvPolynomial (Fin n) ℤ, c ≠ 0 ∧ ∃ m ∉ r, m * C.τ c ∈ Ideal.span {C.equation p} by
    exact H _ P (Nat.lt_succ_self _) hP0
      ⟨1, fun h => Ideal.IsPrime.ne_top ‹_› ((Ideal.eq_top_iff_one _).mpr h),
      by rw [hP, mul_zero]⟩
  intro k
  induction k with
  | zero => intro P h; omega
  | succ k ih =>
    intro P hdeg hP0 ⟨m, hm, hmP⟩
    have hsplit := Polynomial.divX_mul_X_add P
    by_cases h0 : P.coeff 0 = 0
    · rw [h0, map_zero, add_zero] at hsplit
      have hd0 : P.divX ≠ 0 := by
        intro h; rw [h, zero_mul] at hsplit; exact hP0 hsplit.symm
      have hdeg' : P.divX.natDegree < k := by
        have := Polynomial.natDegree_mul_X hd0
        rw [hsplit] at this
        omega
      have hae : Polynomial.aeval (C.equation p) P = Polynomial.aeval (C.equation p) P.divX * C.equation p := by
        conv_lhs => rw [← hsplit]
        rw [map_mul, Polynomial.aeval_X]
      have hz : m * (C.equation p * Polynomial.aeval (C.equation p) P.divX) = 0 := by
        rw [← hmP, hae]; ring
      exact ih P.divX hdeg' hd0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.exists_mul_eq_zero_of_equation_mul M C hft p r hx _ ⟨m, hm, hz⟩)
    · refine ⟨P.coeff 0, h0, m, hm, ?_⟩
      rw [Ideal.mem_span_singleton']
      refine ⟨-(m * Polynomial.aeval (C.equation p) P.divX), ?_⟩
      have he : Polynomial.aeval (C.equation p) P =
          Polynomial.aeval (C.equation p) P.divX * C.equation p + C.τ (P.coeff 0) := by
        conv_lhs => rw [← hsplit]
        rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]; rfl
      rw [he] at hmP
      linear_combination (-1 : T) * hmP

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartTranscendenceDegree.QuasiFiniteCoordinates
