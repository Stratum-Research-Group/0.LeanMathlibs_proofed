import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.SubalgebraComponents
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.ContractionSpans
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.SquaredPi
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

variable {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cπ : K} {nπ : Fin r → ℤ} {cτ : K} {mτ : Fin r → ℤ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.squaredPi_power_eq (hm : mτ D = 2) (a : ℤ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower (cπ ^ 2 * cτ ^ (-(nπ D))) (2 • nπ - (nπ D) • mτ) a = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cπ nπ (2 * a) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cτ mτ (-(nπ D * a)) := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower, single_mul_single]
  congr 1
  · funext i; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply]; push_cast; ring_nf
    simp only [Pi.mul_apply, Pi.ofNat_apply]; ring
  · rw [mul_zpow, ← zpow_natCast, ← zpow_mul, ← zpow_mul]; push_cast; ring_nf

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.squaredPi_eq (hm : mτ D = 2) :
    (single (2 • nπ - (nπ D) • mτ) (cπ ^ 2 * cτ ^ (-(nπ D))) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cπ nπ 2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cτ mτ (-(nπ D)) := by
  have := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.squaredPi_power_eq (cπ := cπ) (nπ := nπ) (cτ := cτ) hm 1
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.monomialPower_one, mul_one, mul_one] at this
  exact this

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.squaredPi_degree_eq_zero (hm : mτ D = 2) : (2 • nπ - (nπ D) • mτ) D = 0 := by
  rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, hm, smul_eq_mul, nsmul_eq_mul]; push_cast; ring

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.squaredPi_coeff_ne_zero (hc : cπ ≠ 0) (hcτ : cτ ≠ 0) : cπ ^ 2 * cτ ^ (-(nπ D)) ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ hc) (zpow_ne_zero _ hcτ)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.monomialPower_mem_weightZero (c : K) {m : Fin r → ℤ} (hm : m D = 0) (a : ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower c m a ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D :=
  _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_weightZero_of_homogeneous D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_monomialPower c m a) (by simp [Pi.smul_apply, hm])

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.squaredPi_mem_zeroPart (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ) (hc : cπ ≠ 0) (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) :
    (single (2 • nπ - (nπ D) • mτ) (cπ ^ 2 * cτ ^ (-(nπ D))) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R := by
  refine (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D R _).2 ⟨?_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_weightZero_of_homogeneous D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_single _ _) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.squaredPi_degree_eq_zero ht.weight_eq_two)⟩
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.squaredPi_eq ht.weight_eq_two]
  exact R.mul_mem (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.monomialPower_natCast_mem (N := 2) hc hπ) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_mem ht.coeff_ne_zero ht.monomial_mem ht.inv_mem _)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.zeroPart_piInverted_le (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ) (hc : cπ ≠ 0) (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) (cπ ^ 2 * cτ ^ (-(nπ D))) (2 • nπ - (nπ D) • mτ) ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted, Algebra.adjoin_le_iff]
  rintro x (hx | hx)
  · exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.le_piInverted ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D R _).1 hx).1
  · rw [Set.mem_singleton_iff] at hx
    rw [hx, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.monomialInverse_eq_monomialPower, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.squaredPi_power_eq ht.weight_eq_two]
    exact Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.monomialPower_mem_piInverted hc hπ _) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.le_piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_mem ht.coeff_ne_zero ht.monomial_mem ht.inv_mem _))

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.mem_zeroPart_piInverted (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ) (hc : cπ ≠ 0) (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r}
    (hx : x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ) (hxW : x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D) :
    x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) (cπ ^ 2 * cτ ^ (-(nπ D))) (2 • nπ - (nπ D) • mτ) := by
  obtain ⟨a, ha, N, rfl⟩ := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.mem_piInverted_iff hc hπ).1 hx
  have hc0 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.squaredPi_coeff_ne_zero (nπ := nπ) (D := D) hc ht.coeff_ne_zero
  have hτ : ∀ b : ℤ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cτ mτ b ∈ R := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_mem ht.coeff_ne_zero ht.monomial_mem ht.inv_mem
  set b := a * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cπ nπ N * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cτ mτ (-(nπ D * N)) with hb
  have e1 : a * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cπ nπ (-(N : ℤ)) = b * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower (cπ ^ 2 * cτ ^ (-(nπ D))) (2 • nπ - (nπ D) • mτ) (-(N : ℤ)) := by
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.squaredPi_power_eq ht.weight_eq_two, hb]
    have : a * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cπ nπ N * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cτ mτ (-(nπ D * N)) * (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cπ nπ (2 * -(N : ℤ)) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cτ mτ (-(nπ D * -(N : ℤ)))) =
        a * ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cπ nπ N * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cπ nπ (2 * -(N : ℤ))) * (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cτ mτ (-(nπ D * N)) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cτ mτ (-(nπ D * -(N : ℤ))))) := by
      ring
    rw [this, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_add hc, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_add ht.coeff_ne_zero]
    have q1 : (N : ℤ) + 2 * -(N : ℤ) = -(N : ℤ) := by ring
    have q2 : -(nπ D * N) + -(nπ D * -(N : ℤ)) = 0 := by ring
    rw [q1, q2, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_zero, mul_one]
  have hbW : b ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D := by
    have e2 : b = a * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cπ nπ (-(N : ℤ)) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower (cπ ^ 2 * cτ ^ (-(nπ D))) (2 • nπ - (nπ D) • mτ) N := by
      rw [e1, mul_assoc, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_add hc0, neg_add_cancel, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_zero, mul_one]
    rw [e2]
    exact Subalgebra.mul_mem _ hxW (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.monomialPower_mem_weightZero _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.squaredPi_degree_eq_zero ht.weight_eq_two) _)
  have hbR : b ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R :=
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D R _).2 ⟨R.mul_mem (R.mul_mem ha (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.monomialPower_natCast_mem hc hπ N)) (hτ _), hbW⟩
  rw [e1]
  exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.mem_piInverted_iff hc0 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.squaredPi_mem_zeroPart ht hc hπ)).2 ⟨b, hbR, N, rfl⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.coordinate_mem_weightZero {D' : Fin r} (h : D' ≠ D) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D' ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D :=
  _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_weightZero_of_homogeneous D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_single _ _) (by simp [Ne.symm h])

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.coordinate_mem_zeroPart {D' : Fin r} (h : D' ≠ D) (hu : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D' ∈ R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D' ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R :=
  (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D R _).2 ⟨hu, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.coordinate_mem_weightZero h⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.divisorIdeal_zeroPart_eq_comap (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ) (hc : cπ ≠ 0) (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) {D' : Fin r}
    (hD' : D' ≠ D) (hu : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D' ∈ R) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) (cπ ^ 2 * cτ ^ (-(nπ D))) (2 • nπ - (nπ D) • mτ) =
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D' R cπ nπ).comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R) := by
  ext f
  rw [Ideal.mem_comap, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.mem_divisorIdeal_iff D' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.coordinate_mem_zeroPart hD' hu), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.mem_divisorIdeal_iff D' hu]
  constructor
  · rintro ⟨N, hN, h, hh, hf⟩
    exact ⟨N, hN, h, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.zeroPart_piInverted_le ht hc hπ hh, hf⟩
  · rintro ⟨N, hN, h, hh, hf⟩
    refine ⟨N, hN, h, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.mem_zeroPart_piInverted ht hc hπ hh ?_, hf⟩
    have hinv : single (-(Pi.single D' 1 : Fin r → ℤ)) (1 : K) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D' = 1 := by
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate, single_mul_single, neg_add_cancel, mul_one]; rfl
    have : h = single (-(Pi.single D' 1 : Fin r → ℤ)) (1 : K) * (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N := by
      show h = _ * ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R f : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N
      rw [hf, ← mul_assoc, hinv, one_mul]
    rw [this]
    refine Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_weightZero_of_homogeneous D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_single _ _) (by simp [Ne.symm hD'])) ?_
    exact Subalgebra.pow_mem _ ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D R _).1 f.2).2 _

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.SquaredPi
