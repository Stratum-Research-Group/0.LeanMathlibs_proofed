import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm.EvaluationSeminorm
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesConditions
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.Flatness
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltIntegralClosureOfNormBound.NonZeroDivisorsModCharacteristic
section
open NNReal
universe u

section
variable {p : ℕ} {S : Type u} [CommRing S]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltIntegralClosureOfNormBound.IsNonZeroDivisorModChar (p : ℕ) (r : S) : Prop := ∀ y z : S, r * y = (p : S) * z → ∃ c : S, y = (p : S) * c

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltIntegralClosureOfNormBound.isNonZeroDivisorModChar_one : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltIntegralClosureOfNormBound.IsNonZeroDivisorModChar p (1 : S) := fun y z h => ⟨z, by rw [← h, one_mul]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltIntegralClosureOfNormBound.isNonZeroDivisorModChar_mul {r r' : S} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltIntegralClosureOfNormBound.IsNonZeroDivisorModChar p r) (h' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltIntegralClosureOfNormBound.IsNonZeroDivisorModChar p r') : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltIntegralClosureOfNormBound.IsNonZeroDivisorModChar p (r * r') := by
  intro y z hyz
  obtain ⟨c, hc⟩ := h (r' * y) z (by rw [← hyz, mul_assoc])
  exact h' y c hc

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltIntegralClosureOfNormBound.isNonZeroDivisorModChar_pow {r : S} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltIntegralClosureOfNormBound.IsNonZeroDivisorModChar p r) (k : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltIntegralClosureOfNormBound.IsNonZeroDivisorModChar p (r ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltIntegralClosureOfNormBound.isNonZeroDivisorModChar_one
  | succ k ih => rw [pow_succ]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltIntegralClosureOfNormBound.isNonZeroDivisorModChar_mul ih h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltIntegralClosureOfNormBound.isNonZeroDivisorModChar_X {n : ℕ} [Fact p.Prime] (τ : MvPolynomial (Fin n) ℤ →+* S) (hτ : τ.Flat) (l : Fin n) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltIntegralClosureOfNormBound.IsNonZeroDivisorModChar p (τ (MvPolynomial.X l)) := by
  intro y z h
  let _ : Algebra (MvPolynomial (Fin n) ℤ) S := τ.toAlgebra
  have : Module.Flat (MvPolynomial (Fin n) ℤ) S := hτ
  have hm := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_span_of_algebraMap_mul_eq (R := MvPolynomial (Fin n) ℤ) (S := S)
    (MvPolynomial.X l) (p : MvPolynomial (Fin n) ℤ) (fun a b hab => ?_) (y := y) (z := z) ?_
  · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hm
    refine ⟨c, ?_⟩
    rw [← hc, mul_comm]
    show τ (p : MvPolynomial (Fin n) ℤ) * c = _
    rw [map_natCast]
  · rw [← map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin n) ℤ) p, MvPolynomial.C_dvd_iff_dvd_coeff]
    intro i
    have e := congrArg (MvPolynomial.coeff (i + Finsupp.single l 1)) hab
    rw [mul_comm (MvPolynomial.X l) a, MvPolynomial.coeff_mul_X,
      ← map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin n) ℤ) p, MvPolynomial.coeff_C_mul] at e
    exact ⟨_, e⟩
  · show τ (MvPolynomial.X l) * y = τ (p : MvPolynomial (Fin n) ℤ) * z
    rw [map_natCast]; exact h
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltIntegralClosureOfNormBound.isNonZeroDivisorModChar_monomial (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltIntegralClosureOfNormBound.IsNonZeroDivisorModChar p (∏ i, D.C.coord i ^ D.C.α i) := by
  have hfl := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.flat_of_formallyEtale_of_essFiniteType D.C.τ D.C.etale D.C.eft
  exact Finset.prod_induction _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltIntegralClosureOfNormBound.IsNonZeroDivisorModChar p) (fun a b ha hb => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltIntegralClosureOfNormBound.isNonZeroDivisorModChar_mul ha hb) _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltIntegralClosureOfNormBound.isNonZeroDivisorModChar_one
    (fun i _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltIntegralClosureOfNormBound.isNonZeroDivisorModChar_pow (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltIntegralClosureOfNormBound.isNonZeroDivisorModChar_X D.C.τ hfl i) _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltIntegralClosureOfNormBound.tilt_boundary_ne_zero (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) : ((D.πRb : D.Rb) : Kb) ≠ 0 := by
  intro h0
  have hπ : D.πRb = 0 := Subtype.ext h0
  have hmk : Ideal.Quotient.mk (Ideal.span {(p : D.S)}) (∏ i, D.C.coord i ^ D.C.α i) = 0 := by
    rw [← D.hπb, hπ, map_zero]
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 hmk)
  obtain ⟨c, hc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltIntegralClosureOfNormBound.isNonZeroDivisorModChar_monomial D 1 z (by rw [mul_one, ← hz, mul_comm])
  have h1 : (1 : D.S ⧸ Ideal.span {(p : D.S)}) = 0 := by
    rw [← map_one (Ideal.Quotient.mk (Ideal.span {(p : D.S)})), hc, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have htriv : ∀ s : D.S ⧸ Ideal.span {(p : D.S)}, s = 0 := fun s => by
    rw [← one_mul s, h1, zero_mul]
  obtain ⟨zz, hzz⟩ := (D.modπb 1).2 1 ⟨0, by rw [htriv (D.ιb 1), htriv (Ideal.Quotient.mk _ _)]⟩
  rw [hπ, zero_pow one_ne_zero, zero_mul] at hzz
  exact one_ne_zero hzz
end

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltIntegralClosureOfNormBound.NonZeroDivisorsModCharacteristic
