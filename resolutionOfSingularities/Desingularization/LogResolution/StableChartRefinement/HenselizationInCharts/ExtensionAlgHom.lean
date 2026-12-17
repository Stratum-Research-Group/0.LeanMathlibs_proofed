import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.FlowSubalgebra
open IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
open Desingularization.LogResolution.LocalMonomialization
namespace SpecializationExtension
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {A : PowerSeriesFlow L} {z' : L} [CompleteSpace Ω]

theorem series_one (P : L →ₐ[k] Ω) (x : Ω) : series A P x 1 = 1 := by
  have h := (termsTendstoZero_algebraMap A P x 1).2
  rwa [map_one, map_one] at h

theorem series_zero (P : L →ₐ[k] Ω) (x : Ω) : series A P x 0 = 0 := by
  have h := (termsTendstoZero_algebraMap A P x 0).2
  rwa [map_zero, map_zero] at h

theorem memCenter_one (A : PowerSeriesFlow L) : MemFlowSubalgebra A 1 := by
  have h := memCenter_algebraMap A 1
  rwa [map_one] at h

theorem memCenter_zero (A : PowerSeriesFlow L) : MemFlowSubalgebra A 0 := by
  have h := memCenter_algebraMap A 0
  rwa [map_zero] at h

noncomputable def extensionAlgHom (H : RadiusHypotheses A z') (P : L →ₐ[k] Ω) (hP : PreservesValuation (normValuation Ω) P) (x : Ω)
    (hx : ‖x‖ ≤ ‖(z' : Ω)‖) : L →ₐ[k] Ω where
  toFun := extensionFun A P x
  map_one' := by
    rw [extensionFun_eq_series_div H hP hx (memCenter_one A) (memCenter_one A) one_ne_zero (div_one 1).symm, series_one, div_one]
  map_mul' f g := by
    obtain ⟨hp, hq, hq0, hf⟩ := memCenter_reprNum_and_reprDen A f
    obtain ⟨hp', hq', hq0', hg⟩ := memCenter_reprNum_and_reprDen A g
    have e : f * g = (reprNum A f * reprNum A g) / (reprDen A f * reprDen A g) := by
      conv_lhs => rw [hf, hg]
      field_simp
    rw [extensionFun_eq_series_div H hP hx (memCenter_mul hp hp') (memCenter_mul hq hq') (mul_ne_zero hq0 hq0') e,
      (termsTendstoZero_mul A P x (termsTendstoZero_of_mem_axisRing H hP hx hp) (termsTendstoZero_of_mem_axisRing H hP hx hp')).2,
      (termsTendstoZero_mul A P x (termsTendstoZero_of_mem_axisRing H hP hx hq) (termsTendstoZero_of_mem_axisRing H hP hx hq')).2]
    unfold extensionFun; rw [mul_div_mul_comm]
  map_zero' := by
    rw [extensionFun_eq_series_div H hP hx (memCenter_zero A) (memCenter_one A) one_ne_zero (zero_div 1).symm, series_zero, zero_div]
  map_add' f g := by
    obtain ⟨hp, hq, hq0, hf⟩ := memCenter_reprNum_and_reprDen A f
    obtain ⟨hp', hq', hq0', hg⟩ := memCenter_reprNum_and_reprDen A g
    have e : f + g = (reprNum A f * reprDen A g + reprNum A g * reprDen A f) / (reprDen A f * reprDen A g) := by
      conv_lhs => rw [hf, hg]
      field_simp
    have n1 := termsTendstoZero_of_mem_axisRing H hP hx (memCenter_mul hp hq')
    have n2 := termsTendstoZero_of_mem_axisRing H hP hx (memCenter_mul hp' hq)
    rw [extensionFun_eq_series_div H hP hx (memCenter_add (memCenter_mul hp hq') (memCenter_mul hp' hq)) (memCenter_mul hq hq') (mul_ne_zero hq0 hq0') e,
      series_add A P x n1 n2,
      (termsTendstoZero_mul A P x (termsTendstoZero_of_mem_axisRing H hP hx hp) (termsTendstoZero_of_mem_axisRing H hP hx hq')).2,
      (termsTendstoZero_mul A P x (termsTendstoZero_of_mem_axisRing H hP hx hp') (termsTendstoZero_of_mem_axisRing H hP hx hq)).2,
      (termsTendstoZero_mul A P x (termsTendstoZero_of_mem_axisRing H hP hx hq) (termsTendstoZero_of_mem_axisRing H hP hx hq')).2]
    have s1 := series_ne_zero H hP hx (termsTendstoZero_of_mem_axisRing H hP hx hq) (coe_ne_zero hq0)
    have s2 := series_ne_zero H hP hx (termsTendstoZero_of_mem_axisRing H hP hx hq') (coe_ne_zero hq0')
    unfold extensionFun; field_simp
  commutes' c := by
    rw [extensionFun_eq_series_div H hP hx (memCenter_algebraMap A c) (memCenter_one A) one_ne_zero (div_one _).symm, series_one, div_one,
      (termsTendstoZero_algebraMap A P x c).2]

theorem extensionAlgHom_apply (H : RadiusHypotheses A z') (P : L →ₐ[k] Ω) (hP : PreservesValuation (normValuation Ω) P) (x : Ω) (hx : ‖x‖ ≤ ‖(z' : Ω)‖)
    (f : L) : extensionAlgHom H P hP x hx f = extensionFun A P x f := rfl

theorem extensionAlgHom_eq_series_of_memCenter (H : RadiusHypotheses A z') (P : L →ₐ[k] Ω) (hP : PreservesValuation (normValuation Ω) P) (x : Ω) (hx : ‖x‖ ≤ ‖(z' : Ω)‖)
    {f : L} (hf : MemFlowSubalgebra A f) : extensionAlgHom H P hP x hx f = series A P x f := by
  rw [extensionAlgHom_apply, extensionFun_eq_series_div H hP hx hf (memCenter_one A) one_ne_zero (div_one f).symm, series_one, div_one]

theorem norm_extensionAlgHom_sub_lt (H : RadiusHypotheses A z') (P : L →ₐ[k] Ω) (hP : PreservesValuation (normValuation Ω) P) (x : Ω) (hx : ‖x‖ ≤ ‖(z' : Ω)‖)
    {f : L} (hf0 : f ≠ 0) : ‖extensionAlgHom H P hP x hx f - P f‖ < ‖P f‖ := by
  obtain ⟨hp, hq, hq0, hf⟩ := memCenter_reprNum_and_reprDen A f
  have hp0 : reprNum A f ≠ 0 := by
    intro h
    rw [h, zero_div] at hf
    exact hf0 hf
  have ePf : P f = P (reprNum A f) / P (reprDen A f) := by rw [← map_div₀, ← hf]
  rw [extensionAlgHom_apply, ePf]
  unfold extensionFun
  have hPp : P (reprNum A f) ≠ 0 := by
    intro h
    have h2 := norm_apply_eq_of_preservesValuation hP (reprNum A f)
    rw [h, norm_zero] at h2
    exact coe_ne_zero hp0 (norm_eq_zero.1 h2.symm)
  have hPq : P (reprDen A f) ≠ 0 := by
    intro h
    have h2 := norm_apply_eq_of_preservesValuation hP (reprDen A f)
    rw [h, norm_zero] at h2
    exact coe_ne_zero hq0 (norm_eq_zero.1 h2.symm)
  refine norm_div_sub_div_lt hPp hPq ?_ ?_
  · rw [norm_apply_eq_of_preservesValuation hP]; exact norm_series_sub_lt_norm H hP hx (termsTendstoZero_of_mem_axisRing H hP hx hp) (coe_ne_zero hp0)
  · rw [norm_apply_eq_of_preservesValuation hP]; exact norm_series_sub_lt_norm H hP hx (termsTendstoZero_of_mem_axisRing H hP hx hq) (coe_ne_zero hq0)

theorem norm_apply_mul_le_norm {P : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) {s : Fin 1 → Ω} (hs : ‖s 0‖ ≤ 1) :
    ‖P z' * s 0‖ ≤ ‖(z' : Ω)‖ := by
  rw [norm_mul, norm_apply_eq_of_preservesValuation hP]
  exact mul_le_of_le_one_right (norm_nonneg _) hs

open Classical in
noncomputable def specializeAt (H : RadiusHypotheses A z') (P : L →ₐ[k] Ω) (s : Fin 1 → Ω) : L →ₐ[k] Ω :=
  if h : PreservesValuation (normValuation Ω) P ∧ ‖s 0‖ ≤ 1 then extensionAlgHom H P h.1 (P z' * s 0) (norm_apply_mul_le_norm h.1 h.2) else P

theorem specializeAt_eq_extensionAlgHom (H : RadiusHypotheses A z') {P : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) {s : Fin 1 → Ω} (hs : ‖s 0‖ ≤ 1) :
    specializeAt H P s = extensionAlgHom H P hP (P z' * s 0) (norm_apply_mul_le_norm hP hs) := by
  rw [specializeAt, dif_pos ⟨hP, hs⟩]

end SpecializationExtension
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
