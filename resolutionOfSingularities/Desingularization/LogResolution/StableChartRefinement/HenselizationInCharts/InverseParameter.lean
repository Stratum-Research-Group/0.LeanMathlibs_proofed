import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.SpecializationApproximation
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace BoundedCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} [CompleteSpace Ω]

theorem hasSum_map_isometric_algEquiv (g : Ω ≃ₐ[k] Ω) (hg : ∀ x, ‖g x‖ = ‖x‖) {s : ℕ → Ω} {x : Ω} (h : HasSum s x) :
    HasSum (fun e => g (s e)) (g x) :=
  h.map g (AddMonoidHomClass.isometry_of_norm g hg).continuous

theorem evalSeries_zero (A : PowerSeriesFlow L) (f : L) : evalSeries A 0 f = f := by
  unfold evalSeries
  rw [tsum_eq_single 0]
  · simp [coeff_zero_apply]
  · intro e he; simp [zero_pow he]

theorem evalSeries_eq_sum_range (A : PowerSeriesFlow L) (β : Ω) {f : L} {d : ℕ} (hd : ∀ e, d < e → A.coeff e f = 0) :
    evalSeries A β f = ∑ e ∈ Finset.range (d + 1), A.coeff e f * β ^ e := by
  unfold evalSeries
  refine (hasSum_sum_of_ne_finset_zero (s := Finset.range (d + 1)) fun e he => ?_).tsum_eq
  rw [Finset.mem_range, not_lt] at he
  rw [hd e (by omega), zero_mul]

end BoundedCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace BoundedCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} [CompleteSpace Ω]

section
variable (A : PowerSeriesFlow L) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussPoint (normValuation Ω) L.val a 1) (z' : L) (j : Fin N)
  (hz : ‖(z' : Ω)‖₊ ≤ A.radius)

noncomputable def inverseParameter : Ω := -((z' : Ω) * a j) / (1 + (A.lawc : Ω) * ((z' : Ω) * a j))

include hG hz in
theorem nnnorm_one_add_lawConst_mul_eq_one : ‖1 + (A.lawc : Ω) * ((z' : Ω) * a j)‖₊ = 1 := by
  have h : ‖(A.lawc : Ω) * ((z' : Ω) * a j)‖₊ < 1 := by
    rw [nnnorm_mul, nnnorm_mul_coord_eq hG]
    calc ‖(A.lawc : Ω)‖₊ * ‖(z' : Ω)‖₊ ≤ 1 * ‖(z' : Ω)‖₊ := by gcongr; exact nnnorm_lawConst_le_one A
      _ < 1 := by rw [one_mul]; exact nnnorm_param_lt_one A z' hz
  rw [IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm (by rw [nnnorm_one]; exact h.ne'), nnnorm_one]
  exact max_eq_left h.le

include hG hz in
theorem nnnorm_inverseParameter_le : ‖inverseParameter A z' j (a := a)‖₊ ≤ ‖(z' : Ω)‖₊ := by
  unfold inverseParameter
  rw [nnnorm_div, nnnorm_neg, nnnorm_one_add_lawConst_mul_eq_one A hG z' j hz, div_one, nnnorm_mul_coord_eq hG]

include hG hz in
theorem inverseParameter_law_eq_zero : inverseParameter A z' j (a := a) + (z' : Ω) * a j + (A.lawc : Ω) * inverseParameter A z' j (a := a) * ((z' : Ω) * a j) = 0 := by
  have h1 : (1 + (A.lawc : Ω) * ((z' : Ω) * a j)) ≠ 0 := by
    intro h; have := nnnorm_one_add_lawConst_mul_eq_one A hG z' j hz; rw [h, nnnorm_zero] at this; exact zero_ne_one this
  have h2 : inverseParameter A z' j (a := a) * (1 + (A.lawc : Ω) * ((z' : Ω) * a j)) = -((z' : Ω) * a j) := by
    unfold inverseParameter; exact div_mul_cancel₀ _ h1
  calc inverseParameter A z' j (a := a) + (z' : Ω) * a j + (A.lawc : Ω) * inverseParameter A z' j (a := a) * ((z' : Ω) * a j)
      = inverseParameter A z' j (a := a) * (1 + (A.lawc : Ω) * ((z' : Ω) * a j)) + (z' : Ω) * a j := by ring
    _ = 0 := by rw [h2]; ring

include hG hz in
theorem hasSum_specializationAlgHom_inverseParameter {f : L} (hf : (f : Ω) ∈ A.Sg) :
    HasSum (fun e => specializationAlgHom A hG z' j hz (coeffElem A e f) * inverseParameter A z' j (a := a) ^ e) (f : Ω) := by
  have h := hasSum_evalSeries_coeffElem_law A hf (X := (z' : Ω) * a j) (Y := inverseParameter A z' j (a := a)) (nnnorm_param_lt_one A z' hz)
    (by rw [nnnorm_mul_coord_eq hG]) (nnnorm_inverseParameter_le A hG z' j hz)
  rw [inverseParameter_law_eq_zero A hG z' j hz, evalSeries_zero] at h
  convert h using 2 with e
  rw [specializationAlgHom_of_mem_axisRing A hG z' j hz (f := coeffElem A e f) (A.Sg_co f e hf)]

end
end BoundedCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
