import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.GroupLawSeries
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace BoundedCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} [CompleteSpace Ω]

theorem coeff_mul_of_toPowerSeries_eq_C (A : PowerSeriesFlow L) {f : L} (hf : A.τ f = PowerSeries.C f) (g : L) (e : ℕ) :
    A.coeff e (f * g) = f * A.coeff e g := by
  simp only [PowerSeriesFlow.coeff, expansionCoeff, map_mul, hf, PowerSeries.coeff_C_mul]
  push_cast; rfl

section
variable (A : PowerSeriesFlow L) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussPoint (normValuation Ω) L.val a 1) (z' : L) (j : Fin N)
  (hz : ‖(z' : Ω)‖₊ ≤ A.radius)

theorem specializationAlgHom_of_toPowerSeries_eq_C {f : L} (hf : A.τ f = PowerSeries.C f) : specializationAlgHom A hG z' j hz f = f := by
  obtain ⟨n, d, hn, hd, h0, e⟩ := exists_num_den_mem_axisRing A f
  rw [specializationAlgHom_apply, specializationFun_eq_div A hG z' j hz hn hd h0 e]
  have hev : evalSeries A ((z' : Ω) * a j) n = f * evalSeries A ((z' : Ω) * a j) d := by
    rw [← e]; unfold evalSeries
    simp only [coeff_mul_of_toPowerSeries_eq_C A hf, mul_assoc]
    exact tsum_mul_left
  rw [hev, mul_div_cancel_right₀ _ (evalSeries_ne_zero_of_mem_axisRing A hG z' j hz hd h0)]

include hG hz in
theorem nnnorm_evalSeries_sub_lt_of_mem_axisRing {f : L} (hf : (f : Ω) ∈ A.Sg) (hf0 : (f : Ω) ≠ 0) (hnt : ¬ A.IsTightAt ‖(z' : Ω)‖₊) :
    ‖evalSeries A ((z' : Ω) * a j) f - f‖₊ < ‖(f : Ω)‖₊ := by
  have hr := nnnorm_param_lt_one A z' hz
  have hfpos : 0 < ‖(f : Ω)‖₊ := nnnorm_pos.mpr hf0
  have hs := hasSum_evalSeries A (coeffBounded_of_mem_axisRing A hf) (nnnorm_mul_coord_le_one_mul A hG z' j hz) hr
  have h1 : HasSum (fun e => A.coeff (e + 1) f * ((z' : Ω) * a j) ^ (e + 1)) (evalSeries A ((z' : Ω) * a j) f - f) := by
    have := (hasSum_nat_add_iff' 1).mpr hs
    simpa [coeff_zero_apply] using this
  set t : ℕ → ℝ≥0 := fun e => ‖A.coeff (e + 1) f * ((z' : Ω) * a j) ^ (e + 1)‖₊ with ht
  have htz : ∀ e, t e = ‖A.coeff (e + 1) f‖₊ * ‖(z' : Ω)‖₊ ^ (e + 1) := fun e => by
    simp only [ht, nnnorm_mul, nnnorm_pow, nnnorm_mul_coord_eq hG]
  have hlt : ∀ e, t e < ‖(f : Ω)‖₊ := by
    intro e
    rw [htz]
    refine lt_of_le_of_ne (isNormNonincreasingOnDisc_mono A (isNormNonincreasingOnDisc_radius A) hz f (e + 1)) fun heq => hnt ⟨f, e + 1, Nat.succ_pos e, hf0, heq⟩
  obtain ⟨E, hE⟩ := exists_pow_lt_of_lt_one (half_pos hfpos) hr
  have hsmall : ∀ e, E ≤ e → t e ≤ ‖(f : Ω)‖₊ / 2 := by
    intro e he
    rw [htz]
    calc ‖A.coeff (e + 1) f‖₊ * ‖(z' : Ω)‖₊ ^ (e + 1) ≤ 1 * ‖(z' : Ω)‖₊ ^ E :=
          mul_le_mul' (by simpa using coeffBounded_of_mem_axisRing A hf (e + 1)) (pow_le_pow_of_le_one zero_le hr.le (by omega))
      _ ≤ ‖(f : Ω)‖₊ / 2 := by rw [one_mul]; exact hE.le
  set C := max (‖(f : Ω)‖₊ / 2) ((Finset.range E).sup t)
  have hC : C < ‖(f : Ω)‖₊ := by
    refine max_lt (half_lt_self hfpos) ?_
    exact (Finset.sup_lt_iff hfpos).mpr fun e _ => hlt e
  refine lt_of_le_of_lt (nnnorm_le_of_hasSum_of_le h1 C fun e => ?_) hC
  by_cases he : e < E
  · exact le_max_of_le_right (Finset.le_sup (f := t) (Finset.mem_range.mpr he))
  · exact le_max_of_le_left (hsmall e (not_lt.mp he))

include hG hz in
theorem nnnorm_specializationAlgHom_sub_lt (hnt : ¬ A.IsTightAt ‖(z' : Ω)‖₊) (f : L) (hf0 : (f : Ω) ≠ 0) :
    ‖specializationAlgHom A hG z' j hz f - f‖₊ < ‖(f : Ω)‖₊ := by
  obtain ⟨n, d, hn, hd, h0, e⟩ := exists_num_den_mem_axisRing A f
  have hn0 : (n : Ω) ≠ 0 := by
    rw [← e]; push_cast; exact mul_ne_zero hf0 h0
  rw [specializationAlgHom_apply, specializationFun_eq_div A hG z' j hz hn hd h0 e]
  have hsd := evalSeries_ne_zero_of_mem_axisRing A hG z' j hz hd h0
  have h1 := nnnorm_evalSeries_sub_lt_of_mem_axisRing A hG z' j hz hn hn0 hnt
  have h2 := nnnorm_evalSeries_sub_lt_of_mem_axisRing A hG z' j hz hd h0 hnt
  have hfe : (f : Ω) = n / d := by rw [← e]; push_cast; field_simp
  set sn := evalSeries A ((z' : Ω) * a j) n
  set sd := evalSeries A ((z' : Ω) * a j) d
  have hnd : sn / sd - (f : Ω) = ((sn - n) * d - n * (sd - d)) / (sd * d) := by
    rw [hfe]; field_simp; ring
  have hsdn : ‖sd‖₊ = ‖(d : Ω)‖₊ := nnnorm_evalSeries_of_mem_axisRing A hG z' j hz hd
  rw [hnd, nnnorm_div, nnnorm_mul, hsdn, hfe, nnnorm_div]
  have hdpos : 0 < ‖(d : Ω)‖₊ := nnnorm_pos.mpr h0
  rw [div_lt_div_iff₀ (mul_pos hdpos hdpos) hdpos]
  have hnum : ‖(sn - n) * d - n * (sd - d)‖₊ < ‖(n : Ω)‖₊ * ‖(d : Ω)‖₊ := by
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.nnnorm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [nnnorm_mul]; exact mul_lt_mul_of_pos_right h1 hdpos
    · rw [nnnorm_neg, nnnorm_mul]; exact mul_lt_mul_of_pos_left h2 (nnnorm_pos.mpr hn0)
  calc ‖(sn - n) * d - n * (sd - d)‖₊ * ‖(d : Ω)‖₊ < ‖(n : Ω)‖₊ * ‖(d : Ω)‖₊ * ‖(d : Ω)‖₊ :=
        mul_lt_mul_of_pos_right hnum hdpos
    _ = _ := by ring

end
end BoundedCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
