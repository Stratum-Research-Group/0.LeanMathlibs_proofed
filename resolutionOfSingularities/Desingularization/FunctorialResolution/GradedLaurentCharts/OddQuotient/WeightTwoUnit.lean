import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.SubalgebraComponents
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}

structure _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit (D : Fin r) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cτ : K) (mτ : Fin r → ℤ) : Prop where
  coeff_ne_zero : cτ ≠ 0
  weight_eq_two : mτ D = 2
  monomial_mem : (single mτ cτ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R
  inv_mem : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cτ mτ ∈ R

variable {cτ : K} {mτ : Fin r → ℤ}

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ) (a : ℤ) : R := ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cτ mτ a, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_mem ht.coeff_ne_zero ht.monomial_mem ht.inv_mem a⟩

@[simp] theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.coe_tauPower (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ) (a : ℤ) : ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht a : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cτ mτ a := rfl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower_mul (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ) (a b : ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht a * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht b = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (a + b) :=
  Subtype.ext (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_add ht.coeff_ne_zero mτ a b)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower_zero (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht 0 = 1 := Subtype.ext (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_zero cτ mτ)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mul_tauPower_neg_mul_tauPower (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ) (x : R) (a : ℤ) : x * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-a) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht a = x := by
  rw [mul_assoc, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower_mul, neg_add_cancel, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower_zero, mul_one]

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.liftToZeroPart (x : R) {m : Fin r → ℤ} (hx : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) m) (hm : m D = 0) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R :=
  ⟨x, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D R _).2 ⟨x.2, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_weightZero_of_homogeneous D hx hm⟩⟩

@[simp] theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.inclusion_liftToZeroPart (x : R) {m : Fin r → ℤ} (hx : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) m) (hm : m D = 0) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.liftToZeroPart x hx hm) = x := rfl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.isHomogeneousOfDegree_mul_tauPower (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ) {x : R} {m : Fin r → ℤ} (hx : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) m) (a : ℤ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree ((x * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht a : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (m + a • mτ) := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_mul hx (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_monomialPower cτ mτ a)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.add_smul_weightTwo_apply (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ) (m : Fin r → ℤ) (a : ℤ) : (m + a • mτ) D = m D + 2 * a := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ht.weight_eq_two]; ring

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_mem_of_map_comap_le (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ) {P : Ideal R} {P0 : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R)}
    (hc : P.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R) = P0) {Q : Ideal R} [Q.IsPrime] (hQ : P0.map (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R) ≤ Q)
    {y : R} {m : Fin r → ℤ} (hy : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) m) (hyP : y ∈ P) : y ∈ Q := by
  have hw : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree ((y ^ 2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(m D)) : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (m + m + (-(m D)) • mτ) := by
    rw [pow_two]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.isHomogeneousOfDegree_mul_tauPower ht (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_mul hy hy) _
  have hD : (m + m + (-(m D)) • mτ) D = 0 := by rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.add_smul_weightTwo_apply ht]; simp only [Pi.add_apply]; ring
  set v := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.liftToZeroPart _ hw hD
  have hvP : v ∈ P0 := by
    rw [← hc, Ideal.mem_comap, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.inclusion_liftToZeroPart]
    exact P.mul_mem_right _ (P.pow_mem_of_mem hyP 2 two_pos)
  have hvQ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R v ∈ Q := hQ (Ideal.mem_map_of_mem _ hvP)
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.inclusion_liftToZeroPart] at hvQ
  have : y ^ 2 ∈ Q := by
    rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mul_tauPower_neg_mul_tauPower ht (y ^ 2) (m D)]; exact Q.mul_mem_right _ hvQ
  exact (inferInstance : Q.IsPrime).mem_of_pow_mem 2 this

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit
