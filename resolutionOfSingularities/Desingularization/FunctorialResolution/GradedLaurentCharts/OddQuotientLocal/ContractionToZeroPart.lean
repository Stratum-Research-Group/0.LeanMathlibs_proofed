import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.DegreeProjections
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.SubalgebraComponents
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.HomogeneousColon
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.OddIdealLocalGenerator.OddIdealLocalGenerator
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.ContractionToZeroPart
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cτ : K} {mτ : Fin r → ℤ}

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.homogeneousToZeroPart (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ) {z : R} {n : Fin r → ℤ} (hz : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n)
    (hn : Odd (n D)) {w : R} (hw : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (w : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R :=
  if he : Even (hw.choose D) then _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.normalizeToZeroPart ht w hw.choose_spec he
  else _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.normalizeToZeroPart ht (z * w) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_mul hz hw.choose_spec) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.even_apply_add_of_odd_of_not_even hn he)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.parameterToZeroPart_eq_homogeneousToZeroPart (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ) {z : R} {n : Fin r → ℤ} (hz : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n)
    (hn : Odd (n D)) {d : ℕ} {y : Fin d → R} (hy : ∀ j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (j : Fin d) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.parameterToZeroPart ht hz hn hy j = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.homogeneousToZeroPart ht hz hn (hy j) := rfl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.homogeneousToZeroPart_spec (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ) {z : R} {n : Fin r → ℤ} (hz : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) n)
    (hn : Odd (n D)) {w : R} (hw : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (w : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) :
    (Even (hw.choose D) ∧ w = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.homogeneousToZeroPart ht hz hn hw) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (hw.choose D / 2)) ∨
    (Odd (hw.choose D) ∧ z * w = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.homogeneousToZeroPart ht hz hn hw) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht ((n + hw.choose) D / 2)) := by
  by_cases he : Even (hw.choose D)
  · left; refine ⟨he, ?_⟩
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.homogeneousToZeroPart, dif_pos he, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.normalizeToZeroPart_mul_tauPower]
  · right; refine ⟨Int.not_even_iff_odd.1 he, ?_⟩
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.homogeneousToZeroPart, dif_neg he, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.normalizeToZeroPart_mul_tauPower]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.mem_span_singleton_of_inclusion_eq_mul (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) {a μ0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R} {c : R} (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R a = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R μ0 * c) :
    a ∈ Ideal.span {μ0} := by
  rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartProjection_zeroPartInclusion hR a, h, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartProjection_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.component_mem_comap_inclusion (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) {J : Ideal R} (hJ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R J) {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R}
    (hx : x ∈ J.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R)) (p : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.subalgebraComponent (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPart_graded (D := D) hR) p x ∈ J.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R) := by
  rw [Ideal.mem_comap] at hx ⊢
  have := hJ _ hx p (hR _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R x).2 p)
  exact this

variable {P : Ideal R} {z s : R} {n q : Fin r → ℤ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.map_comap_le_span_homogeneousToZeroPart (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ) [hPp : P.IsPrime] (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.OddIdealLocalGenerator D R P z s n q)
    {P0 : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R)} [P0.IsPrime] (hc : P.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R) = P0)
    {J : Ideal R} (hJ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R J) {w : R} (hw : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (w : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
    (hJw : J.map (algebraMap R (Localization.AtPrime P)) =
      Ideal.span {algebraMap R (Localization.AtPrime P) w}) :
    (J.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R)).map (algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) (Localization.AtPrime P0)) ≤
      Ideal.span {algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) (Localization.AtPrime P0) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.homogeneousToZeroPart ht h.isHomogeneousOfDegree_generator h.odd_generatorWeight hw)} := by
  have h0 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPart_graded (D := D) hR
  have hw' := hw.choose_spec
  set m := hw.choose
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.sum_subalgebraComponent h0 x]
  refine Ideal.sum_mem _ fun p _ => ?_
  have hxp := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.component_mem_comap_inclusion hR hJ hx p
  set x0 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.subalgebraComponent h0 p x
  have hx0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R x0 : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) p := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_component p _
  rw [Ideal.mem_comap] at hxp ⊢
  have h1 : algebraMap R (Localization.AtPrime P) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R x0) ∈
      (Ideal.span {w}).map (algebraMap R (Localization.AtPrime P)) := by
    rw [Ideal.map_span, Set.image_singleton, ← hJw]; exact Ideal.mem_map_of_mem _ hxp
  obtain ⟨s1, hs1, hs1x⟩ := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.algebraMap_mem_map_localization_iff P _ _).1 h1
  obtain ⟨s2, p2, hs2, hs2P, hs2x⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.exists_homogeneous_notMem_mul_mem_of_mul_mem hR (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.isHomogeneousIdeal_span_singleton hR hw') hx0 hs1 hs1x
  obtain ⟨S, p', hS, he, hSP, hSx⟩ := h.exists_even_weight_notMem_mul_mem hs2 hs2P hs2x
  obtain ⟨B, hB⟩ := Ideal.mem_span_singleton'.1 hSx
  have hSn : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.normalizeToZeroPart ht S hS he ∉ P0 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.normalizeToZeroPart_notMem ht hc hS he hSP
  have hsn : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.normalizeToZeroPart ht s h.isHomogeneousOfDegree_denominator h.even_denominatorWeight ∉ P0 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.normalizeToZeroPart_notMem ht hc h.isHomogeneousOfDegree_denominator h.even_denominatorWeight h.denominator_notMem
  have key : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.normalizeToZeroPart ht s h.isHomogeneousOfDegree_denominator h.even_denominatorWeight * (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.normalizeToZeroPart ht S hS he * x0) ∈ Ideal.span {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.homogeneousToZeroPart ht h.isHomogeneousOfDegree_generator h.odd_generatorWeight hw} := by
    have hX : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.normalizeToZeroPart ht S hS he * x0) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(p' D / 2)) * B * w := by
      rw [map_mul, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.inclusion_normalizeToZeroPart, mul_right_comm, ← hB]; ring
    rcases _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.homogeneousToZeroPart_spec ht h.isHomogeneousOfDegree_generator h.odd_generatorWeight hw with ⟨hev, hwe⟩ | ⟨hod, hzw⟩
    · refine Ideal.mul_mem_left _ _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.mem_span_singleton_of_inclusion_eq_mul hR (c := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(p' D / 2)) * B * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (m D / 2)) ?_)
      rw [hX]; conv_lhs => rw [hwe]
      ring
    · have e1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.normalizeToZeroPart ht S hS he * x0 = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartProjection D hR (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.degreeProjection (D := D) hR (-(m D)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(p' D / 2)) * B) * w) := by
        rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartProjection_mul_of_isHomogeneousOfDegree hR _ hw', ← hX, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartProjection_zeroPartInclusion]
      have hodd : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.degreeProjection (D := D) hR (-(m D)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(p' D / 2)) * B) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R :=
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_odd_mem_oddIdeal hR (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(p' D / 2)) * B) hod.neg
      obtain ⟨g', hg'⟩ := Ideal.mem_span_singleton'.1 (h.denominator_mul_mem_span _ hodd)
      rw [e1, ← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartProjection_mul]
      have e2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.normalizeToZeroPart ht s h.isHomogeneousOfDegree_denominator h.even_denominatorWeight) * (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.degreeProjection (D := D) hR (-(m D)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(p' D / 2)) * B) * w) =
          _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.homogeneousToZeroPart ht h.isHomogeneousOfDegree_generator h.odd_generatorWeight hw) * (g' * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(q D / 2)) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht ((n + m) D / 2)) := by
        rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.inclusion_normalizeToZeroPart]
        have : s * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(q D / 2)) * (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.degreeProjection (D := D) hR (-(m D)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(p' D / 2)) * B) * w) =
            _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(q D / 2)) * (s * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.degreeProjection (D := D) hR (-(m D)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(p' D / 2)) * B)) * w := by ring
        rw [this, ← hg']
        have : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(q D / 2)) * (g' * z) * w = g' * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(q D / 2)) * (z * w) := by ring
        rw [this, hzw]; ring
      rw [e2, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartProjection_mul]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have h2 := Ideal.mem_map_of_mem (algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) (Localization.AtPrime P0)) key
  rw [Ideal.map_span, Set.image_singleton, map_mul, map_mul, ← mul_assoc] at h2
  have hu1 := IsLocalization.map_units (Localization.AtPrime P0) (⟨_, hsn⟩ : P0.primeCompl)
  have hu2 := IsLocalization.map_units (Localization.AtPrime P0) (⟨_, hSn⟩ : P0.primeCompl)
  exact (Ideal.unit_mul_mem_iff_mem _ (hu1.mul hu2)).1 h2

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.span_homogeneousToZeroPart_le_map_comap (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ) [hPp : P.IsPrime] (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.OddIdealLocalGenerator D R P z s n q)
    {P0 : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R)} [P0.IsPrime] (hc : P.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R) = P0)
    {J : Ideal R} (hJ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R J) {w : R} (hw : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (w : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
    (hJw : J.map (algebraMap R (Localization.AtPrime P)) =
      Ideal.span {algebraMap R (Localization.AtPrime P) w}) :
    Ideal.span {algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) (Localization.AtPrime P0) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.homogeneousToZeroPart ht h.isHomogeneousOfDegree_generator h.odd_generatorWeight hw)} ≤
      (J.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R)).map (algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) (Localization.AtPrime P0)) := by
  rw [Ideal.span_le, Set.singleton_subset_iff]
  have hw' := hw.choose_spec
  set m := hw.choose
  have h1 : algebraMap R (Localization.AtPrime P) w ∈ J.map (algebraMap R (Localization.AtPrime P)) := by
    rw [hJw]; exact Ideal.mem_span_singleton_self _
  obtain ⟨s1, hs1, hs1w⟩ := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.algebraMap_mem_map_localization_iff P _ _).1 h1
  obtain ⟨s2, p2, hs2, hs2P, hs2w⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.exists_homogeneous_notMem_mul_mem_of_mul_mem hR hJ hw' hs1 hs1w
  obtain ⟨S, p', hS, he, hSP, hSw⟩ := h.exists_even_weight_notMem_mul_mem hs2 hs2P hs2w
  have hSn : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.normalizeToZeroPart ht S hS he ∉ P0 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.normalizeToZeroPart_notMem ht hc hS he hSP
  have key : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.normalizeToZeroPart ht S hS he * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.homogeneousToZeroPart ht h.isHomogeneousOfDegree_generator h.odd_generatorWeight hw ∈ J.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R) := by
    rw [Ideal.mem_comap, map_mul, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.inclusion_normalizeToZeroPart]
    rcases _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.homogeneousToZeroPart_spec ht h.isHomogeneousOfDegree_generator h.odd_generatorWeight hw with ⟨hev, hwe⟩ | ⟨hod, hzw⟩
    · have : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.homogeneousToZeroPart ht h.isHomogeneousOfDegree_generator h.odd_generatorWeight hw) = w * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(m D / 2)) := by
        rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.homogeneousToZeroPart, dif_pos hev, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.inclusion_normalizeToZeroPart]
      rw [this]
      have : S * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(p' D / 2)) * (w * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(m D / 2))) =
          (S * w) * (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(p' D / 2)) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(m D / 2))) := by ring
      rw [this]; exact J.mul_mem_right _ hSw
    · have hne : ¬ Even (m D) := Int.not_even_iff_odd.2 hod
      have : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.homogeneousToZeroPart ht h.isHomogeneousOfDegree_generator h.odd_generatorWeight hw) = z * w * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-((n + m) D / 2)) := by
        rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.homogeneousToZeroPart, dif_neg hne, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.inclusion_normalizeToZeroPart]
      rw [this]
      have : S * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(p' D / 2)) * (z * w * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-((n + m) D / 2))) =
          (S * w) * (z * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(p' D / 2)) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-((n + m) D / 2))) := by ring
      rw [this]; exact J.mul_mem_right _ hSw
  have h2 := Ideal.mem_map_of_mem (algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) (Localization.AtPrime P0)) key
  rw [map_mul] at h2
  exact (Ideal.unit_mul_mem_iff_mem _
    (IsLocalization.map_units (Localization.AtPrime P0) (⟨_, hSn⟩ : P0.primeCompl))).1 h2

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.map_comap_eq_span_homogeneousToZeroPart (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ) [hPp : P.IsPrime] (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.OddIdealLocalGenerator D R P z s n q)
    {P0 : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R)} [P0.IsPrime] (hc : P.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R) = P0)
    {J : Ideal R} (hJ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R J) {w : R} (hw : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (w : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
    (hJw : J.map (algebraMap R (Localization.AtPrime P)) =
      Ideal.span {algebraMap R (Localization.AtPrime P) w}) :
    (J.comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R)).map (algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) (Localization.AtPrime P0)) =
      Ideal.span {algebraMap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) (Localization.AtPrime P0) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.homogeneousToZeroPart ht h.isHomogeneousOfDegree_generator h.odd_generatorWeight hw)} :=
  le_antisymm (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.map_comap_le_span_homogeneousToZeroPart hR ht h hc hJ hw hJw) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.span_homogeneousToZeroPart_le_map_comap hR ht h hc hJ hw hJw)

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.ContractionToZeroPart
