import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.QuotientRepresentation
open IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace LiftedCoordinateAction
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {A : FormalFlow L} {z' : L} [CompleteSpace Ω]

theorem seriesSum_one (P : L →ₐ[k] Ω) (x : Ω) : seriesSum A P x 1 = 1 := by
  have h := (termsTendstoZero_algebraMap A P x 1).2
  rwa [map_one, map_one] at h

theorem seriesSum_zero (P : L →ₐ[k] Ω) (x : Ω) : seriesSum A P x 0 = 0 := by
  have h := (termsTendstoZero_algebraMap A P x 0).2
  rwa [map_zero, map_zero] at h

theorem memSubalgebra_one (A : FormalFlow L) : MemSubalgebra A 1 := by
  unfold MemSubalgebra
  rw [OneMemClass.coe_one]
  exact one_mem _

theorem memSubalgebra_zero (A : FormalFlow L) : MemSubalgebra A 0 := by
  unfold MemSubalgebra
  rw [ZeroMemClass.coe_zero]
  exact zero_mem _

noncomputable def extendAlgHom (H : RadiusHypotheses A z') (P : L →ₐ[k] Ω) (hP : PreservesValuation (normValuation Ω) P) (x : Ω)
    (hx : ‖x‖ ≤ ‖(z' : Ω)‖) : L →ₐ[k] Ω where
  toFun := extendFun A P x
  map_one' := by
    rw [extendFun_eq_div H hP hx (memSubalgebra_one A) (memSubalgebra_one A) one_ne_zero (div_one 1).symm, seriesSum_one, div_one]
  map_mul' f g := by
    obtain ⟨hp, hq, hq0, hf⟩ := reprNum_reprDen_spec A f
    obtain ⟨hp', hq', hq0', hg⟩ := reprNum_reprDen_spec A g
    have e : f * g = (reprNum A f * reprNum A g) / (reprDen A f * reprDen A g) := by
      conv_lhs => rw [hf, hg]
      field_simp
    rw [extendFun_eq_div H hP hx (memSubalgebra_mul hp hp') (memSubalgebra_mul hq hq') (mul_ne_zero hq0 hq0') e,
      (termsTendstoZero_mul A P x (termsTendstoZero_of_mem_axisRing H hP hx hp) (termsTendstoZero_of_mem_axisRing H hP hx hp')).2,
      (termsTendstoZero_mul A P x (termsTendstoZero_of_mem_axisRing H hP hx hq) (termsTendstoZero_of_mem_axisRing H hP hx hq')).2]
    unfold extendFun
    rw [mul_div_mul_comm]
  map_zero' := by
    rw [extendFun_eq_div H hP hx (memSubalgebra_zero A) (memSubalgebra_one A) one_ne_zero (zero_div 1).symm, seriesSum_zero, zero_div]
  map_add' f g := by
    obtain ⟨hp, hq, hq0, hf⟩ := reprNum_reprDen_spec A f
    obtain ⟨hp', hq', hq0', hg⟩ := reprNum_reprDen_spec A g
    have e : f + g = (reprNum A f * reprDen A g + reprNum A g * reprDen A f) / (reprDen A f * reprDen A g) := by
      conv_lhs => rw [hf, hg]
      field_simp
    have n1 := termsTendstoZero_of_mem_axisRing H hP hx (memSubalgebra_mul hp hq')
    have n2 := termsTendstoZero_of_mem_axisRing H hP hx (memSubalgebra_mul hp' hq)
    rw [extendFun_eq_div H hP hx (memSubalgebra_add (memSubalgebra_mul hp hq') (memSubalgebra_mul hp' hq)) (memSubalgebra_mul hq hq') (mul_ne_zero hq0 hq0') e,
      seriesSum_add A P x n1 n2,
      (termsTendstoZero_mul A P x (termsTendstoZero_of_mem_axisRing H hP hx hp) (termsTendstoZero_of_mem_axisRing H hP hx hq')).2,
      (termsTendstoZero_mul A P x (termsTendstoZero_of_mem_axisRing H hP hx hp') (termsTendstoZero_of_mem_axisRing H hP hx hq)).2,
      (termsTendstoZero_mul A P x (termsTendstoZero_of_mem_axisRing H hP hx hq) (termsTendstoZero_of_mem_axisRing H hP hx hq')).2]
    have s1 := seriesSum_ne_zero H hP hx (termsTendstoZero_of_mem_axisRing H hP hx hq) (coe_ne_zero hq0)
    have s2 := seriesSum_ne_zero H hP hx (termsTendstoZero_of_mem_axisRing H hP hx hq') (coe_ne_zero hq0')
    unfold extendFun
    field_simp
  commutes' c := by
    rcases le_total ‖algebraMap k Ω c‖ 1 with hc | hc
    · rw [extendFun_eq_div H hP hx (memSubalgebra_algebraMap A c hc) (memSubalgebra_one A) one_ne_zero (div_one _).symm, seriesSum_one, div_one,
        (termsTendstoZero_algebraMap A P x c).2]
    · have hc0 : c ≠ 0 := by
        rintro rfl
        rw [map_zero, norm_zero] at hc
        exact absurd hc (by norm_num)
      have hi : ‖algebraMap k Ω c⁻¹‖ ≤ 1 := by
        rw [map_inv₀, norm_inv]
        exact inv_le_one_of_one_le₀ hc
      rw [extendFun_eq_div H hP hx (memSubalgebra_one A) (memSubalgebra_algebraMap A c⁻¹ hi) (by simpa using hc0)
        (by rw [map_inv₀, one_div, inv_inv]), seriesSum_one, (termsTendstoZero_algebraMap A P x c⁻¹).2, map_inv₀, one_div, inv_inv]

theorem extendAlgHom_apply (H : RadiusHypotheses A z') (P : L →ₐ[k] Ω) (hP : PreservesValuation (normValuation Ω) P) (x : Ω) (hx : ‖x‖ ≤ ‖(z' : Ω)‖)
    (f : L) : extendAlgHom H P hP x hx f = extendFun A P x f := rfl

theorem extendAlgHom_eq_seriesSum_of_memSubalgebra (H : RadiusHypotheses A z') (P : L →ₐ[k] Ω) (hP : PreservesValuation (normValuation Ω) P) (x : Ω) (hx : ‖x‖ ≤ ‖(z' : Ω)‖)
    {f : L} (hf : MemSubalgebra A f) : extendAlgHom H P hP x hx f = seriesSum A P x f := by
  rw [extendAlgHom_apply, extendFun_eq_div H hP hx hf (memSubalgebra_one A) one_ne_zero (div_one f).symm, seriesSum_one, div_one]

theorem norm_extendAlgHom_sub_lt (H : RadiusHypotheses A z') (P : L →ₐ[k] Ω) (hP : PreservesValuation (normValuation Ω) P) (x : Ω) (hx : ‖x‖ ≤ ‖(z' : Ω)‖)
    {f : L} (hf0 : f ≠ 0) : ‖extendAlgHom H P hP x hx f - P f‖ < ‖P f‖ := by
  obtain ⟨hp, hq, hq0, hf⟩ := reprNum_reprDen_spec A f
  have hp0 : reprNum A f ≠ 0 := by
    intro h
    rw [h, zero_div] at hf
    exact hf0 hf
  have ePf : P f = P (reprNum A f) / P (reprDen A f) := by rw [← map_div₀, ← hf]
  rw [extendAlgHom_apply, ePf]
  unfold extendFun
  have hPp : P (reprNum A f) ≠ 0 := by
    intro h
    have h2 := norm_apply_of_preservesValuation hP (reprNum A f)
    rw [h, norm_zero] at h2
    exact coe_ne_zero hp0 (norm_eq_zero.1 h2.symm)
  have hPq : P (reprDen A f) ≠ 0 := by
    intro h
    have h2 := norm_apply_of_preservesValuation hP (reprDen A f)
    rw [h, norm_zero] at h2
    exact coe_ne_zero hq0 (norm_eq_zero.1 h2.symm)
  refine norm_div_sub_div_lt_norm_div hPp hPq ?_ ?_
  · rw [norm_apply_of_preservesValuation hP]
    exact norm_seriesSum_sub_lt H hP hx (termsTendstoZero_of_mem_axisRing H hP hx hp) (coe_ne_zero hp0)
  · rw [norm_apply_of_preservesValuation hP]
    exact norm_seriesSum_sub_lt H hP hx (termsTendstoZero_of_mem_axisRing H hP hx hq) (coe_ne_zero hq0)

theorem norm_apply_mul_le_norm {P : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) {s : Fin 1 → Ω} (hs : ‖s 0‖ ≤ 1) :
    ‖P z' * s 0‖ ≤ ‖(z' : Ω)‖ := by
  rw [norm_mul, norm_apply_of_preservesValuation hP]
  exact mul_le_of_le_one_right (norm_nonneg _) hs

open Classical in
noncomputable def axisAction (H : RadiusHypotheses A z') (P : L →ₐ[k] Ω) (s : Fin 1 → Ω) : L →ₐ[k] Ω :=
  if h : PreservesValuation (normValuation Ω) P ∧ ‖s 0‖ ≤ 1 then extendAlgHom H P h.1 (P z' * s 0) (norm_apply_mul_le_norm h.1 h.2) else P

theorem axisAction_eq_extendAlgHom (H : RadiusHypotheses A z') {P : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) {s : Fin 1 → Ω} (hs : ‖s 0‖ ≤ 1) :
    axisAction H P s = extendAlgHom H P hP (P z' * s 0) (norm_apply_mul_le_norm hP hs) := by
  rw [axisAction, dif_pos ⟨hP, hs⟩]

end LiftedCoordinateAction
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
