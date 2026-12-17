import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.ComponentSpans
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.DegreeProjections
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.EvenUnit
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.KrullDimension
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.SubalgebraComponents
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.ZeroPartParameters
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.HomogeneousColon
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.OddIdealLocalGenerator.OddIdealLocalGenerator
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cτ : K} {mτ : Fin r → ℤ}

structure _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.OddIdealLocalGenerator (D : Fin r) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (P : Ideal R) (z s : R) (n q : Fin r → ℤ) : Prop where
  isHomogeneousOfDegree_generator : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n
  odd_generatorWeight : Odd (n D)
  isHomogeneousOfDegree_denominator : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) q
  even_denominatorWeight : Even (q D)
  denominator_notMem : s ∉ P
  denominator_mul_mem_span : ∀ b ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R, s * b ∈ Ideal.span {z}

variable {P : Ideal R} {z s : R} {n q : Fin r → ℤ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.OddIdealLocalGenerator.generator_notMem [hPp : P.IsPrime] (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.OddIdealLocalGenerator D R P z s n q) {b : R} (hb : b ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R) (hbP : b ∉ P) :
    z ∉ P := by
  intro hz
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (h.denominator_mul_mem_span b hb)
  have : s * b ∈ P := by rw [← hc]; exact P.mul_mem_left c hz
  exact (hPp.mem_or_mem this).elim h.denominator_notMem hbP

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.OddIdealLocalGenerator.exists_even_weight_notMem_mul_mem [hPp : P.IsPrime] (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.OddIdealLocalGenerator D R P z s n q) {J : Ideal R} {w S : R} {p : Fin r → ℤ}
    (hS : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (S : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) p) (hSP : S ∉ P) (hSw : S * w ∈ J) :
    ∃ (S' : R) (p' : Fin r → ℤ), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (S' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) p' ∧ Even (p' D) ∧ S' ∉ P ∧ S' * w ∈ J := by
  by_cases he : Even (p D)
  · exact ⟨S, p, hS, he, hSP, hSw⟩
  · have hSo : S ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_oddIdeal_of_homogeneous S hS (Int.not_even_iff_odd.1 he)
    have hzP := h.generator_notMem hSo hSP
    refine ⟨z * S, n + p, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_mul h.isHomogeneousOfDegree_generator hS, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.even_apply_add_of_odd_of_not_even h.odd_generatorWeight he,
      fun hh => (hPp.mem_or_mem hh).elim hzP hSP, ?_⟩
    rw [mul_assoc]; exact J.mul_mem_left _ hSw

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.normalizeToZeroPart_notMem (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ) {P0 : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R)} (hc : P.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R) = P0)
    {S : R} {p : Fin r → ℤ} (hS : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (S : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) p) (he : Even (p D)) (hSP : S ∉ P) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.normalizeToZeroPart ht S hS he ∉ P0 := by
  intro h
  rw [← hc, Ideal.mem_comap] at h
  apply hSP
  rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.normalizeToZeroPart_mul_tauPower ht S hS he]; exact P.mul_mem_right _ h

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.normalize_mul_mem_span_parameterToZeroPart (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ) (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.OddIdealLocalGenerator D R P z s n q)
    {d : ℕ} {y : Fin d → R} (hy : ∀ j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R)
    (hg : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R g ∈ Ideal.span (Set.range y)) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.normalizeToZeroPart ht s h.isHomogeneousOfDegree_denominator h.even_denominatorWeight * g ∈ Ideal.span (Set.range (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.parameterToZeroPart ht h.isHomogeneousOfDegree_generator h.odd_generatorWeight hy)) := by
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hg
  set S0 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.normalizeToZeroPart ht s h.isHomogeneousOfDegree_denominator h.even_denominatorWeight with hS0
  have e0 : S0 * g = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartProjection D hR (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R S0 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R g) := by rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartProjection_mul, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartProjection_zeroPartInclusion]
  rw [e0, ← hb, Finset.mul_sum, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartProjection_sum]
  refine Ideal.sum_mem _ fun j _ => ?_
  rw [smul_eq_mul, ← mul_assoc, mul_comm (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R S0)]
  have hm := (hy j).choose_spec
  set m := (hy j).choose
  have hmem : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.parameterToZeroPart ht h.isHomogeneousOfDegree_generator h.odd_generatorWeight hy j ∈ Ideal.span (Set.range (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.parameterToZeroPart ht h.isHomogeneousOfDegree_generator h.odd_generatorWeight hy)) := Ideal.subset_span ⟨j, rfl⟩
  by_cases he : Even (m D)
  · have hμ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.parameterToZeroPart ht h.isHomogeneousOfDegree_generator h.odd_generatorWeight hy j = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.normalizeToZeroPart ht (y j) hm he := dif_pos he
    generalize b j * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R S0 = c
    have : c * y j = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.parameterToZeroPart ht h.isHomogeneousOfDegree_generator h.odd_generatorWeight hy j) * (c * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (m D / 2)) := by
      rw [hμ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.inclusion_normalizeToZeroPart, show y j * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(m D / 2)) * (c * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (m D / 2)) =
        c * (y j * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(m D / 2)) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (m D / 2)) by ring, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mul_tauPower_neg_mul_tauPower]
    rw [this, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartProjection_mul]; exact Ideal.mul_mem_right _ _ hmem
  · have hμ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.parameterToZeroPart ht h.isHomogeneousOfDegree_generator h.odd_generatorWeight hy j = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.normalizeToZeroPart ht (z * y j) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_mul h.isHomogeneousOfDegree_generator hm) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.even_apply_add_of_odd_of_not_even h.odd_generatorWeight he) :=
      dif_neg he
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartProjection_mul_of_isHomogeneousOfDegree hR _ hm]
    have hS0h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree ((S0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (q + (-(q D / 2)) • mτ) := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.isHomogeneousOfDegree_normalizeToZeroPart ht s h.isHomogeneousOfDegree_denominator h.even_denominatorWeight
    have hS0D : (q + (-(q D / 2)) • mτ) D = 0 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.add_neg_half_smul_apply_eq_zero ht h.even_denominatorWeight
    have eprj : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.degreeProjection (D := D) hR (-(m D)) (b j * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R S0) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.degreeProjection (D := D) hR (-(m D)) (b j) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R S0 := by
      apply Subtype.ext
      show _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D (-(m D)) ((b j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (S0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D (-(m D)) (b j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * (S0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_mul_homogeneous D _ _ hS0h, hS0D, sub_zero]
    have hodd' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.degreeProjection (D := D) hR (-(m D)) (b j * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R S0) ∈ Ideal.span {z} := by
      have hι : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R S0 = s * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(q D / 2)) := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.inclusion_normalizeToZeroPart ht s h.isHomogeneousOfDegree_denominator h.even_denominatorWeight
      rw [eprj, hι]
      have he' := he
      rw [Int.not_even_iff_odd] at he'
      have key := h.denominator_mul_mem_span _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_odd_mem_oddIdeal hR (b j) he'.neg)
      have e2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.degreeProjection (D := D) hR (-(m D)) (b j) * (s * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(q D / 2))) =
          s * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.degreeProjection (D := D) hR (-(m D)) (b j) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(q D / 2)) := by ring
      rw [e2]; exact Ideal.mul_mem_right _ _ key
    obtain ⟨g', hg'⟩ := Ideal.mem_span_singleton'.1 hodd'
    rw [← hg']
    have : g' * z * y j = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.parameterToZeroPart ht h.isHomogeneousOfDegree_generator h.odd_generatorWeight hy j) * (g' * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht ((n + m) D / 2)) := by
      rw [hμ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.inclusion_normalizeToZeroPart, show z * y j * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-((n + m) D / 2)) * (g' * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht ((n + m) D / 2)) =
        g' * (z * y j * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-((n + m) D / 2)) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht ((n + m) D / 2)) by ring, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mul_tauPower_neg_mul_tauPower, mul_assoc]
    rw [this, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartProjection_mul]; exact Ideal.mul_mem_right _ _ hmem

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.exists_zeroPart_notMem_mul_mem_span (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ) [hPp : P.IsPrime] (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.OddIdealLocalGenerator D R P z s n q)
    (hP : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P) {P0 : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R)}
    (hc : P.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R) = P0) {d : ℕ} (y : Fin d → R) (hy : ∀ j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
    (hrsp : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y) {f0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R} {m : Fin r → ℤ} (hf : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (f0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) m) (hfP : f0 ∈ P0) :
    ∃ s0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R, s0 ∉ P0 ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R (s0 * f0) ∈ Ideal.span (Set.range y) := by
  have hfP' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R f0 ∈ P := by rw [← Ideal.mem_comap, hc]; exact hfP
  obtain ⟨s', q', hs', hsP, hsJ⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.exists_homogeneous_notMem_mul_mem_span hR hP y hy hrsp hf hfP'
  obtain ⟨S, p, hS, he, hSP, hSJ⟩ := h.exists_even_weight_notMem_mul_mem hs' hsP hsJ
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.exists_zeroPart_unit_of_even ht hc hS he hSP hSJ

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.isRegularLocalRing_zeroPart_parameters (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) [hN : IsNoetherianRing R] (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ)
    [hPp : P.IsPrime] (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.OddIdealLocalGenerator D R P z s n q) (hP : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P) {P0 : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R)} [hP0p : P0.IsPrime]
    (hP0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) P0) (hc : P.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R) = P0) {d : ℕ} {y : Fin d → R}
    (hy : ∀ j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hrsp : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y) :
    IsRegularLocalRing (Localization.AtPrime P0) ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P0 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.parameterToZeroPart ht h.isHomogeneousOfDegree_generator h.odd_generatorWeight hy) := by
  have hN0 : IsNoetherianRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPart_isNoetherianRing hR hN
  have : IsNoetherianRing (Localization.AtPrime P0) :=
    IsLocalization.isNoetherianRing P0.primeCompl _ hN0
  have h0 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPart_graded (D := D) hR
  have hS0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.normalizeToZeroPart ht s h.isHomogeneousOfDegree_denominator h.even_denominatorWeight ∉ P0 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.normalizeToZeroPart_notMem ht hc h.isHomogeneousOfDegree_denominator h.even_denominatorWeight h.denominator_notMem
  have hspan : Ideal.span (Set.range (fun j => algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) (Localization.AtPrime P0)
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.parameterToZeroPart ht h.isHomogeneousOfDegree_generator h.odd_generatorWeight hy j))) = IsLocalRing.maximalIdeal (Localization.AtPrime P0) := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P0 _).2 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartParameter_mem ht h.isHomogeneousOfDegree_generator h.odd_generatorWeight hc hy hrsp j)
    · rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
      intro x hx
      rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.sum_subalgebraComponent h0 x]
      refine Ideal.sum_mem _ fun q _ => ?_
      obtain ⟨s0, hs0, hsJ⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.exists_zeroPart_notMem_mul_mem_span hR ht h hP hc y hy hrsp (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_component q _) (hP0 x hx q _)
      have h1 := Ideal.mem_map_of_mem (algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) (Localization.AtPrime P0))
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.normalize_mul_mem_span_parameterToZeroPart hR ht h hy _ hsJ)
      rw [Ideal.map_span, ← Set.range_comp, map_mul, map_mul] at h1
      rw [Ideal.mem_comap]
      have hu1 := IsLocalization.map_units (Localization.AtPrime P0) (⟨_, hS0⟩ : P0.primeCompl)
      have hu2 := IsLocalization.map_units (Localization.AtPrime P0) (⟨s0, hs0⟩ : P0.primeCompl)
      rw [← mul_assoc] at h1
      exact (Ideal.unit_mul_mem_iff_mem _ (hu1.mul hu2)).1 h1
  have hdim1 : ringKrullDim (Localization.AtPrime P0) ≤ d :=
    (ringKrullDim_le_spanFinrank_maximalIdeal _).trans (by rw [← hspan]; exact_mod_cast _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.spanFinrank_range_le _)
  have hdim2 : (d : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime P0) := by
    rw [← hrsp.2]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.ringKrullDim_localization_le hR ht hP hc
  have hdim : ringKrullDim (Localization.AtPrime P0) = d := le_antisymm hdim1 hdim2
  refine ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_, hspan, hdim⟩
  rw [hdim, ← hspan]; exact_mod_cast _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.spanFinrank_range_le _

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.OddIdealLocalGenerator.OddIdealLocalGenerator
