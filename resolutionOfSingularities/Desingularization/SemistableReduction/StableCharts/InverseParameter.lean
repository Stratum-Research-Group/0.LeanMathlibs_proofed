import Desingularization.SemistableReduction.StableCharts.NonTightTranslationEstimates
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
namespace BoundedCoefficients
open Desingularization.SemistableReduction.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} [CompleteSpace Ω]

theorem mem_henselization_of_hasSum {F : IntermediateField k Ω} {x : Ω} (hsep : IsSeparable F x) {s : ℕ → Ω}
    (hs : ∀ n, ∑ e ∈ Finset.range n, s e ∈ F) (hx : HasSum s x) : x ∈ Desingularization.henselization (normValuation Ω) F := by
  refine ⟨hsep, fun ε hε => ?_⟩
  have ht := hx.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨n, hn⟩ := ht ε (by exact_mod_cast hε)
  refine ⟨_, hs n, ?_⟩
  have := hn n le_rfl
  rw [dist_eq_norm] at this
  show ‖x - _‖₊ < ε
  rw [← NNReal.coe_lt_coe, coe_nnnorm, norm_sub_rev]; exact this

theorem axisSeries_zero (A : FormalFlow L) (f : L) : axisSeries A 0 f = f := by
  unfold axisSeries
  rw [tsum_eq_single 0]
  · simp [coeff_zero_eq_self]
  · intro e he; simp [zero_pow he]

theorem axisSeries_eq_sum_range (A : FormalFlow L) (β : Ω) {f : L} {d : ℕ} (hd : ∀ e, d < e → A.coeff e f = 0) :
    axisSeries A β f = ∑ e ∈ Finset.range (d + 1), A.coeff e f * β ^ e := by
  unfold axisSeries
  refine (hasSum_sum_of_ne_finset_zero (s := Finset.range (d + 1)) fun e he => ?_).tsum_eq
  rw [Finset.mem_range, not_lt] at he
  rw [hd e (by omega), zero_mul]

theorem mem_of_hasSum_of_eventually_zero {F : IntermediateField k Ω} {s : ℕ → Ω} {x : Ω} (hx : HasSum s x) {d : ℕ}
    (hd : ∀ e, d < e → s e = 0) (hs : ∀ e, s e ∈ F) : x ∈ F := by
  have h2 : HasSum s (∑ e ∈ Finset.range (d + 1), s e) := hasSum_sum_of_ne_finset_zero fun e he => by
    rw [Finset.mem_range, not_lt] at he; exact hd e (by omega)
  rw [hx.unique h2]
  exact sum_mem fun e _ => hs e

end BoundedCoefficients
end Desingularization.SemistableReduction.FormalFlows

namespace Desingularization.SemistableReduction.FormalFlows
namespace BoundedCoefficients
open Desingularization.SemistableReduction.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} [CompleteSpace Ω]

section
variable (A : FormalFlow L) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussTuple (normValuation Ω) L.val a 1) (z' : L) (j : Fin N)
  (hz : ‖(z' : Ω)‖₊ ≤ A.radius)

noncomputable def inverseParameter : Ω := -((z' : Ω) * a j) / (1 + (A.lawc : Ω) * ((z' : Ω) * a j))

include hG hz in
theorem nnnorm_one_add_lawConst_mul_eq_one : ‖1 + (A.lawc : Ω) * ((z' : Ω) * a j)‖₊ = 1 := by
  have h : ‖(A.lawc : Ω) * ((z' : Ω) * a j)‖₊ < 1 := by
    rw [nnnorm_mul, nnnorm_mul_gaussTuple_eq hG]
    calc ‖(A.lawc : Ω)‖₊ * ‖(z' : Ω)‖₊ ≤ 1 * ‖(z' : Ω)‖₊ := by gcongr; exact nnnorm_lawConst_le_one A
      _ < 1 := by rw [one_mul]; exact nnnorm_lt_one A z' hz
  rw [IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm (by rw [nnnorm_one]; exact h.ne'), nnnorm_one]
  exact max_eq_left h.le

include hG hz in
theorem nnnorm_inverseParameter_le : ‖inverseParameter A z' j (a := a)‖₊ ≤ ‖(z' : Ω)‖₊ := by
  unfold inverseParameter
  rw [nnnorm_div, nnnorm_neg, nnnorm_one_add_lawConst_mul_eq_one A hG z' j hz, div_one, nnnorm_mul_gaussTuple_eq hG]

include hG hz in
theorem inverseParameter_groupLaw_eq_zero : inverseParameter A z' j (a := a) + (z' : Ω) * a j + (A.lawc : Ω) * inverseParameter A z' j (a := a) * ((z' : Ω) * a j) = 0 := by
  have h1 : (1 + (A.lawc : Ω) * ((z' : Ω) * a j)) ≠ 0 := by
    intro h; have := nnnorm_one_add_lawConst_mul_eq_one A hG z' j hz; rw [h, nnnorm_zero] at this; exact zero_ne_one this
  have h2 : inverseParameter A z' j (a := a) * (1 + (A.lawc : Ω) * ((z' : Ω) * a j)) = -((z' : Ω) * a j) := by
    unfold inverseParameter; exact div_mul_cancel₀ _ h1
  calc inverseParameter A z' j (a := a) + (z' : Ω) * a j + (A.lawc : Ω) * inverseParameter A z' j (a := a) * ((z' : Ω) * a j)
      = inverseParameter A z' j (a := a) * (1 + (A.lawc : Ω) * ((z' : Ω) * a j)) + (z' : Ω) * a j := by ring
    _ = 0 := by rw [h2]; ring

include hG hz in
theorem hasSum_translateAlgHom_axisCoeff_inverseParameter {f : L} (hf : (f : Ω) ∈ A.Sg) :
    HasSum (fun e => translateAlgHom A hG z' j hz (axisCoeff A e f) * inverseParameter A z' j (a := a) ^ e) (f : Ω) := by
  have h := hasSum_axisSeries_groupLaw A hf (X := (z' : Ω) * a j) (Y := inverseParameter A z' j (a := a)) (nnnorm_lt_one A z' hz)
    (by rw [nnnorm_mul_gaussTuple_eq hG]) (nnnorm_inverseParameter_le A hG z' j hz)
  rw [inverseParameter_groupLaw_eq_zero A hG z' j hz, axisSeries_zero] at h
  convert h using 2 with e
  rw [translateAlgHom_of_mem_localSubalgebra A hG z' j hz (f := axisCoeff A e f) (A.Sg_co f e hf)]

end
end BoundedCoefficients
end Desingularization.SemistableReduction.FormalFlows
