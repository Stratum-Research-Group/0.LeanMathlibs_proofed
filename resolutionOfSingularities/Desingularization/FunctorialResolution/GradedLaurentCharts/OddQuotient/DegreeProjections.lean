import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.ComponentSpans
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.SubalgebraComponents
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.DegreeProjections
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cτ : K} {mτ : Fin r → ℤ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.add_neg_half_smul_apply_eq_zero (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ) {m : Fin r → ℤ} (he : Even (m D)) :
    (m + (-(m D / 2)) • mτ) D = 0 := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.add_smul_weightTwo_apply ht]
  obtain ⟨t, ht'⟩ := he
  omega

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.normalizeToZeroPart (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ) (x : R) {m : Fin r → ℤ} (hx : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) m)
    (he : Even (m D)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R :=
  _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.liftToZeroPart (x * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(m D / 2))) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.isHomogeneousOfDegree_mul_tauPower ht hx _) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.add_neg_half_smul_apply_eq_zero ht he)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.inclusion_normalizeToZeroPart (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ) (x : R) {m : Fin r → ℤ} (hx : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) m)
    (he : Even (m D)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.normalizeToZeroPart ht x hx he) = x * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(m D / 2)) := rfl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.isHomogeneousOfDegree_normalizeToZeroPart (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ) (x : R) {m : Fin r → ℤ} (hx : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) m)
    (he : Even (m D)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.normalizeToZeroPart ht x hx he : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (m + (-(m D / 2)) • mτ) :=
  _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.isHomogeneousOfDegree_mul_tauPower ht hx _

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.normalizeToZeroPart_mul_tauPower (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ) (x : R) {m : Fin r → ℤ} (hx : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) m)
    (he : Even (m D)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.normalizeToZeroPart ht x hx he) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (m D / 2) = x := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mul_tauPower_neg_mul_tauPower ht x _

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.even_apply_add_of_odd_of_not_even {n m : Fin r → ℤ} (hn : Odd (n D)) (hm : ¬ Even (m D)) :
    Even ((n + m) D) := by
  rw [Int.not_even_iff_odd] at hm
  simp only [Pi.add_apply]
  exact hn.add_odd hm

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.parameterToZeroPart (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ) {z : R} {n : Fin r → ℤ} (hz : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n)
    (hn : Odd (n D)) {d : ℕ} {y : Fin d → R} (hy : ∀ j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (j : Fin d) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R :=
  if he : Even ((hy j).choose D) then _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.normalizeToZeroPart ht (y j) (hy j).choose_spec he
  else _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.normalizeToZeroPart ht (z * y j) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_mul hz (hy j).choose_spec) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.even_apply_add_of_odd_of_not_even hn he)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.projection_projection (D : Fin r) (c : ℤ) (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D c (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D c f) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D c f := by
  ext q
  simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.coeff_directionProjection]
  split_ifs <;> rfl

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.degreeProjection (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (c : ℤ) (x : R) : R := ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D c x, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_mem hR D c x.2⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartProjection_mul_of_isHomogeneousOfDegree (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (b : R) {h : R} {m : Fin r → ℤ}
    (hh : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) m) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartProjection D hR (b * h) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartProjection D hR (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.degreeProjection (D := D) hR (-(m D)) b * h) := by
  apply Subtype.ext
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.coe_zeroPartProjection, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.coe_zeroPartProjection, Subalgebra.coe_mul, Subalgebra.coe_mul, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_mul_homogeneous D 0 _ hh,
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_mul_homogeneous D 0 _ hh, zero_sub]
  show _ = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D (-(m D)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D (-(m D)) (b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) * (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.projection_projection]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartProjection_zero (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartProjection D hR (0 : R) = 0 := Subtype.ext (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_zero D 0)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartProjection_sum (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) {ι : Type*} (s : Finset ι) (f : ι → R) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartProjection D hR (∑ i ∈ s, f i) = ∑ i ∈ s, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartProjection D hR (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartProjection_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartProjection_add, ih]

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.DegreeProjections
