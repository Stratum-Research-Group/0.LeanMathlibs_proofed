import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.DegreeProjections
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.SubalgebraComponents
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit
import Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.DegreeOneGenerator
import Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.LocalFlatness
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.InclusionFlat
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cτ : K} {mτ : Fin r → ℤ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.support_degree_eq_one {w : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hw : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D 1 w = w) : ∀ n ∈ w.coeff.support, n D = 1 := by
  intro n hn
  rw [Finsupp.mem_support_iff, ← hw, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.coeff_directionProjection] at hn
  by_contra h
  exact hn (if_neg h)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.degreeOne_mem_local_generator (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (𝔭 : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R)) [h𝔭 : 𝔭.IsPrime] (m0 : R)
    (hm0 : ∀ (f : R) (φ : Fin r → ℤ), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) φ → φ D = 1 →
      ∃ a b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R, a ∉ 𝔭 ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R a * f = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R b * m0)
    (w : R) (hw : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D 1 (w : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = w) :
    ∃ a b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R, a ∉ 𝔭 ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R a * w = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R b * m0 := by
  rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.sum_subalgebraComponent hR w]
  refine Finset.sum_induction _ (fun u => ∃ a b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R, a ∉ 𝔭 ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R a * u = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R b * m0)
    (fun u v hu hv => ?_) ⟨1, 0, h𝔭.ne_top ∘ (Ideal.eq_top_iff_one _).2, by simp⟩ (fun n hn => ?_)
  · obtain ⟨a1, b1, hu1, hu2⟩ := hu
    obtain ⟨a2, b2, hv1, hv2⟩ := hv
    refine ⟨a1 * a2, a2 * b1 + a1 * b2, fun h => ?_, ?_⟩
    · rcases h𝔭.mem_or_mem h with h | h
      · exact hu1 h
      · exact hv1 h
    · have e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R (a1 * a2) * (u + v) =
          _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R a2 * (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R a1 * u) + _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R a1 * (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R a2 * v) := by
        rw [map_mul]; ring
      rw [e, hu2, hv2, map_add, map_mul, map_mul]; ring
  · exact hm0 _ n (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_component n _) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.support_degree_eq_one hw n hn)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.degreeProjection_local_generator (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ) (𝔭 : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R)) [h𝔭 : 𝔭.IsPrime]
    (m0 : R) (hm0 : ∀ (f : R) (φ : Fin r → ℤ), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) φ → φ D = 1 →
      ∃ a b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R, a ∉ 𝔭 ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R a * f = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R b * m0) (x : R) (c : ℤ) :
    ∃ a b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R, a ∉ 𝔭 ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R a * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.degreeProjection (D := D) hR c x =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R b * (if Even c then _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (c / 2) else _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (c / 2) * m0) := by
  have hmD : ((-(c / 2)) • mτ) D = -(c / 2) * 2 := by
    simp only [Pi.smul_apply, smul_eq_mul, ht.weight_eq_two]
  by_cases hc : Even c
  · rw [if_pos hc]
    have hmem : ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.degreeProjection (D := D) hR c x * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(c / 2)) : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R := by
      refine (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D R _).2 ⟨(_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.degreeProjection (D := D) hR c x * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(c / 2))).2, ?_⟩
      have e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D 0 ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.degreeProjection (D := D) hR c x * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(c / 2)) : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) =
          ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.degreeProjection (D := D) hR c x * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(c / 2)) : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := by
        show _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D 0 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D c (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cτ mτ (-(c / 2))) =
          _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D c (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cτ mτ (-(c / 2))
        rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_mul_homogeneous D 0 _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_monomialPower cτ mτ _), hmD]
        obtain ⟨j, hj⟩ := hc
        have : (0 : ℤ) - -(c / 2) * 2 = c := by omega
        rw [this, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.projection_projection]
      rw [← e]
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_zero_mem_weightZero D 0 _ rfl
    refine ⟨1, ⟨_, hmem⟩, h𝔭.ne_top ∘ (Ideal.eq_top_iff_one _).2, ?_⟩
    rw [map_one, one_mul]
    show _ = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.degreeProjection (D := D) hR c x * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(c / 2))) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (c / 2)
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mul_tauPower_neg_mul_tauPower]
  · rw [if_neg hc]
    have hw : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D 1 ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.degreeProjection (D := D) hR c x * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(c / 2)) : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) =
        ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.degreeProjection (D := D) hR c x * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(c / 2)) : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := by
      show _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D 1 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D c (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cτ mτ (-(c / 2))) =
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D c (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cτ mτ (-(c / 2))
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_mul_homogeneous D 1 _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_monomialPower cτ mτ _), hmD]
      have : (1 : ℤ) - -(c / 2) * 2 = c := by
        rw [Int.not_even_iff_odd] at hc
        obtain ⟨j, hj⟩ := hc
        omega
      rw [this, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.projection_projection]
    obtain ⟨a, b, hg1, hg2⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.degreeOne_mem_local_generator hR 𝔭 m0 hm0 _ hw
    refine ⟨a, b, hg1, ?_⟩
    have e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.degreeProjection (D := D) hR c x = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.degreeProjection (D := D) hR c x * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(c / 2))) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (c / 2) :=
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mul_tauPower_neg_mul_tauPower ht _ _).symm
    rw [e, ← mul_assoc, hg2]
    ring

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.zeroPart_inclusion_flat (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ)
    (hyp : ∀ (P : Ideal R) [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R ≤ P →
      ∃ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D R, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R).map (algebraMap _ (Localization.AtPrime P)) =
        Ideal.span {algebraMap _ (Localization.AtPrime P) z}) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R).toRingHom.Flat := by
  refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.zeroPart_inclusion_flat_of_local hR fun 𝔭 h𝔭 => ?_
  have hP : 𝔭.IsPrime := h𝔭.isPrime
  obtain ⟨m0, hm0⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.exists_local_generator_degreeOne hR ht hyp 𝔭
  exact ⟨fun c => if Even c then _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (c / 2) else _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (c / 2) * m0,
    fun x c => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.degreeProjection_local_generator hR ht 𝔭 m0 hm0 x c⟩

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.InclusionFlat
