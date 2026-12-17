import Desingularization.SemistableReduction.StableCharts.CoordinateRingQuotients
open IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace HenselianPresentation
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {A : FormalFlow L} {z' : L} [CompleteSpace Ω]

theorem termSeries_one (P : L →ₐ[k] Ω) (x : Ω) : termSeries A P x 1 = 1 := by
  have h := (termsTendstoZero_algebraMap A P x 1).2
  rwa [map_one, map_one] at h

theorem termSeries_zero (P : L →ₐ[k] Ω) (x : Ω) : termSeries A P x 0 = 0 := by
  have h := (termsTendstoZero_algebraMap A P x 0).2
  rwa [map_zero, map_zero] at h

theorem memCoordinateRing_one (A : FormalFlow L) : MemCoordinateRing A 1 := by
  have h := memCoordinateRing_algebraMap A 1
  rwa [map_one] at h

theorem memCoordinateRing_zero (A : FormalFlow L) : MemCoordinateRing A 0 := by
  have h := memCoordinateRing_algebraMap A 0
  rwa [map_zero] at h

noncomputable def seriesAlgHom (H : RadiusHypotheses A z') (P : L →ₐ[k] Ω) (hP : IsOverValuation (normValuation Ω) P) (x : Ω)
    (hx : ‖x‖ ≤ ‖(z' : Ω)‖) : L →ₐ[k] Ω where
  toFun := seriesQuotient A P x
  map_one' := by
    rw [seriesQuotient_eq_div H hP hx (memCoordinateRing_one A) (memCoordinateRing_one A) one_ne_zero (div_one 1).symm, termSeries_one, div_one]
  map_mul' f g := by
    obtain ⟨hp, hq, hq0, hf⟩ := memCoordinateRing_repr_and_eq_div A f
    obtain ⟨hp', hq', hq0', hg⟩ := memCoordinateRing_repr_and_eq_div A g
    have e : f * g = (reprNumerator A f * reprNumerator A g) / (reprDenominator A f * reprDenominator A g) := by
      conv_lhs => rw [hf, hg]
      field_simp
    rw [seriesQuotient_eq_div H hP hx (memCoordinateRing_mul hp hp') (memCoordinateRing_mul hq hq') (mul_ne_zero hq0 hq0') e,
      (termsTendstoZero_mul A P x (termsTendstoZero_of_mem_localSubalgebra H hP hx hp) (termsTendstoZero_of_mem_localSubalgebra H hP hx hp')).2,
      (termsTendstoZero_mul A P x (termsTendstoZero_of_mem_localSubalgebra H hP hx hq) (termsTendstoZero_of_mem_localSubalgebra H hP hx hq')).2]
    unfold seriesQuotient; rw [mul_div_mul_comm]
  map_zero' := by
    rw [seriesQuotient_eq_div H hP hx (memCoordinateRing_zero A) (memCoordinateRing_one A) one_ne_zero (zero_div 1).symm, termSeries_zero, zero_div]
  map_add' f g := by
    obtain ⟨hp, hq, hq0, hf⟩ := memCoordinateRing_repr_and_eq_div A f
    obtain ⟨hp', hq', hq0', hg⟩ := memCoordinateRing_repr_and_eq_div A g
    have e : f + g = (reprNumerator A f * reprDenominator A g + reprNumerator A g * reprDenominator A f) / (reprDenominator A f * reprDenominator A g) := by
      conv_lhs => rw [hf, hg]
      field_simp
    have n1 := termsTendstoZero_of_mem_localSubalgebra H hP hx (memCoordinateRing_mul hp hq')
    have n2 := termsTendstoZero_of_mem_localSubalgebra H hP hx (memCoordinateRing_mul hp' hq)
    rw [seriesQuotient_eq_div H hP hx (memCoordinateRing_add (memCoordinateRing_mul hp hq') (memCoordinateRing_mul hp' hq)) (memCoordinateRing_mul hq hq') (mul_ne_zero hq0 hq0') e,
      termSeries_add A P x n1 n2,
      (termsTendstoZero_mul A P x (termsTendstoZero_of_mem_localSubalgebra H hP hx hp) (termsTendstoZero_of_mem_localSubalgebra H hP hx hq')).2,
      (termsTendstoZero_mul A P x (termsTendstoZero_of_mem_localSubalgebra H hP hx hp') (termsTendstoZero_of_mem_localSubalgebra H hP hx hq)).2,
      (termsTendstoZero_mul A P x (termsTendstoZero_of_mem_localSubalgebra H hP hx hq) (termsTendstoZero_of_mem_localSubalgebra H hP hx hq')).2]
    have s1 := termSeries_ne_zero H hP hx (termsTendstoZero_of_mem_localSubalgebra H hP hx hq) (coe_ne_zero hq0)
    have s2 := termSeries_ne_zero H hP hx (termsTendstoZero_of_mem_localSubalgebra H hP hx hq') (coe_ne_zero hq0')
    unfold seriesQuotient; field_simp
  commutes' c := by
    rw [seriesQuotient_eq_div H hP hx (memCoordinateRing_algebraMap A c) (memCoordinateRing_one A) one_ne_zero (div_one _).symm, termSeries_one, div_one,
      (termsTendstoZero_algebraMap A P x c).2]

theorem seriesAlgHom_apply (H : RadiusHypotheses A z') (P : L →ₐ[k] Ω) (hP : IsOverValuation (normValuation Ω) P) (x : Ω) (hx : ‖x‖ ≤ ‖(z' : Ω)‖)
    (f : L) : seriesAlgHom H P hP x hx f = seriesQuotient A P x f := rfl

theorem seriesAlgHom_eq_termSeries (H : RadiusHypotheses A z') (P : L →ₐ[k] Ω) (hP : IsOverValuation (normValuation Ω) P) (x : Ω) (hx : ‖x‖ ≤ ‖(z' : Ω)‖)
    {f : L} (hf : MemCoordinateRing A f) : seriesAlgHom H P hP x hx f = termSeries A P x f := by
  rw [seriesAlgHom_apply, seriesQuotient_eq_div H hP hx hf (memCoordinateRing_one A) one_ne_zero (div_one f).symm, termSeries_one, div_one]

theorem norm_seriesAlgHom_sub_lt (H : RadiusHypotheses A z') (P : L →ₐ[k] Ω) (hP : IsOverValuation (normValuation Ω) P) (x : Ω) (hx : ‖x‖ ≤ ‖(z' : Ω)‖)
    {f : L} (hf0 : f ≠ 0) : ‖seriesAlgHom H P hP x hx f - P f‖ < ‖P f‖ := by
  obtain ⟨hp, hq, hq0, hf⟩ := memCoordinateRing_repr_and_eq_div A f
  have hp0 : reprNumerator A f ≠ 0 := by
    intro h
    rw [h, zero_div] at hf
    exact hf0 hf
  have ePf : P f = P (reprNumerator A f) / P (reprDenominator A f) := by rw [← map_div₀, ← hf]
  rw [seriesAlgHom_apply, ePf]
  unfold seriesQuotient
  have hPp : P (reprNumerator A f) ≠ 0 := by
    intro h
    have h2 := norm_map_of_isOverValuation hP (reprNumerator A f)
    rw [h, norm_zero] at h2
    exact coe_ne_zero hp0 (norm_eq_zero.1 h2.symm)
  have hPq : P (reprDenominator A f) ≠ 0 := by
    intro h
    have h2 := norm_map_of_isOverValuation hP (reprDenominator A f)
    rw [h, norm_zero] at h2
    exact coe_ne_zero hq0 (norm_eq_zero.1 h2.symm)
  refine norm_div_sub_div_lt hPp hPq ?_ ?_
  · rw [norm_map_of_isOverValuation hP]; exact norm_termSeries_sub_lt H hP hx (termsTendstoZero_of_mem_localSubalgebra H hP hx hp) (coe_ne_zero hp0)
  · rw [norm_map_of_isOverValuation hP]; exact norm_termSeries_sub_lt H hP hx (termsTendstoZero_of_mem_localSubalgebra H hP hx hq) (coe_ne_zero hq0)

theorem norm_map_mul_le {P : L →ₐ[k] Ω} (hP : IsOverValuation (normValuation Ω) P) {s : Fin 1 → Ω} (hs : ‖s 0‖ ≤ 1) :
    ‖P z' * s 0‖ ≤ ‖(z' : Ω)‖ := by
  rw [norm_mul, norm_map_of_isOverValuation hP]
  exact mul_le_of_le_one_right (norm_nonneg _) hs

open Classical in
noncomputable def pointAction (H : RadiusHypotheses A z') (P : L →ₐ[k] Ω) (s : Fin 1 → Ω) : L →ₐ[k] Ω :=
  if h : IsOverValuation (normValuation Ω) P ∧ ‖s 0‖ ≤ 1 then seriesAlgHom H P h.1 (P z' * s 0) (norm_map_mul_le h.1 h.2) else P

theorem pointAction_eq_seriesAlgHom (H : RadiusHypotheses A z') {P : L →ₐ[k] Ω} (hP : IsOverValuation (normValuation Ω) P) {s : Fin 1 → Ω} (hs : ‖s 0‖ ≤ 1) :
    pointAction H P s = seriesAlgHom H P hP (P z' * s 0) (norm_map_mul_le hP hs) := by
  rw [pointAction, dif_pos ⟨hP, hs⟩]

end HenselianPresentation
end Desingularization.SemistableReduction.FormalFlows
