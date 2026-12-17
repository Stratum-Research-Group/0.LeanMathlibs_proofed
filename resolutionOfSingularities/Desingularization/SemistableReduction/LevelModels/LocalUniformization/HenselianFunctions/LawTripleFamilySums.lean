import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LawTripleFamily
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace BoundedCoefficients
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} [CompleteSpace Ω]

theorem nnnorm_lawConstant_le_one (A : FormalFlow L) : ‖(A.lawc : Ω)‖₊ ≤ 1 := by
  have h := A.law_le
  rw [← NNReal.coe_le_coe]
  simpa using h

theorem summable_norm_lawTripleFamily (A : FormalFlow L) {f : L} (hf : (f : Ω) ∈ A.Sg) {X Y : Ω} {ρ : ℝ≥0} (hρ : ρ < 1)
    (hX : ‖X‖₊ ≤ ρ) (hY : ‖Y‖₊ ≤ ρ) : Summable (fun x => ‖lawTripleFamily A f (A.lawc : Ω) X Y x‖) := by
  have hμ1 : NNReal.sqrt ρ < 1 := by
    have h := NNReal.sqrt_lt_sqrt.mpr hρ
    rwa [NNReal.sqrt_one] at h
  have hμρ : ρ ≤ NNReal.sqrt ρ ^ 2 := by rw [NNReal.sq_sqrt]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_) (summable_pow_mul_pow_mul_pow hμ1)
  have h := nnnorm_lawTripleFamily_le A hf (nnnorm_lawConstant_le_one A) hμ1 hμρ hX hY x
  rw [← NNReal.coe_le_coe] at h
  simpa using h

theorem hasSum_lawTripleFamily_over_exponents (A : FormalFlow L) (f : L) (c X Y : Ω) (n : ℕ) :
    HasSum (fun ee : ℕ × ℕ => lawTripleFamily A f c X Y (n, ee)) (A.coeff n f * (Y + X + c * Y * X) ^ n) :=
  (hasSum_lawCoeff_mul_pow c Y X n).mul_left (A.coeff n f)

theorem hasSum_lawTripleFamily_over_degree (A : FormalFlow L) (f : L) (X Y : Ω) (ee : ℕ × ℕ) :
    HasSum (fun n : ℕ => lawTripleFamily A f (A.lawc : Ω) X Y (n, ee)) (A.coeff ee.2 (coeffInField A ee.1 f) * Y ^ ee.1 * X ^ ee.2) := by
  have hz : ∀ n ∉ Finset.range (ee.1 + ee.2 + 1), lawTripleFamily A f (A.lawc : Ω) X Y (n, ee) = 0 := by
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    unfold lawTripleFamily
    rw [lawCoeff_eq_zero_of_add_lt _ (show ee.1 + ee.2 < n by omega)]
    simp
  have heq : ∑ n ∈ Finset.range (ee.1 + ee.2 + 1), lawTripleFamily A f (A.lawc : Ω) X Y (n, ee) =
      A.coeff ee.2 (coeffInField A ee.1 f) * Y ^ ee.1 * X ^ ee.2 := by
    have hlaw := A.law f ee.1 ee.2
    rw [show A.coeff ee.2 (coeffInField A ee.1 f) = seriesCoeff A.τ ee.2 (PowerSeries.coeff ee.1 (A.τ f)) from rfl, hlaw,
      Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold lawTripleFamily FormalFlow.coeff
    ring
  exact heq ▸ hasSum_sum_of_ne_finset_zero hz

theorem hasSum_coeff_coeffInField_mul_pow_mul_pow (A : FormalFlow L) {f : L} (hf : (f : Ω) ∈ A.Sg) {X Y : Ω} {ρ : ℝ≥0} (hρ : ρ < 1)
    (hX : ‖X‖₊ ≤ ρ) (e₁ : ℕ) :
    HasSum (fun e₂ : ℕ => A.coeff (e₁, e₂).2 (coeffInField A (e₁, e₂).1 f) * Y ^ (e₁, e₂).1 * X ^ (e₁, e₂).2)
      (evalSeries A X (coeffInField A e₁ f) * Y ^ e₁) := by
  have hce : ((coeffInField A e₁ f : L) : Ω) ∈ A.Sg := A.Sg_co f e₁ hf
  have h := (hasSum_evalSeries A (coeffBounded_one_of_mem_axisRing A hce) (show ‖X‖₊ ≤ 1 * ρ by rw [one_mul]; exact hX) hρ).mul_right (Y ^ e₁)
  have e : (fun e₂ : ℕ => A.coeff (e₁, e₂).2 (coeffInField A (e₁, e₂).1 f) * Y ^ (e₁, e₂).1 * X ^ (e₁, e₂).2) =
      fun i => A.coeff i (coeffInField A e₁ f) * X ^ i * Y ^ e₁ := by
    funext e₂
    dsimp only
    ring
  rw [e]
  exact h

theorem hasSum_evalSeries_coeffInField_mul_pow (A : FormalFlow L) {f : L} (hf : (f : Ω) ∈ A.Sg) {X Y : Ω} {ρ : ℝ≥0} (hρ : ρ < 1)
    (hX : ‖X‖₊ ≤ ρ) (hY : ‖Y‖₊ ≤ ρ) :
    HasSum (fun e => evalSeries A X (coeffInField A e f) * Y ^ e) (evalSeries A (Y + X + (A.lawc : Ω) * Y * X) f) := by
  set F := lawTripleFamily A f (A.lawc : Ω) X Y with hF
  have hT : HasSum F (∑' x, F x) := (summable_norm_lawTripleFamily A hf hρ hX hY).of_norm.hasSum
  have hWρ : ‖Y + X + (A.lawc : Ω) * Y * X‖₊ ≤ 1 * ρ := by
    rw [one_mul]
    exact nnnorm_add_add_mul_le _ Y X (nnnorm_lawConstant_le_one A) hρ hX hY
  have h1 := HasSum.prod_fiberwise (f := F) hT (hasSum_lawTripleFamily_over_exponents A f (A.lawc : Ω) X Y)
  have hTW := h1.unique (hasSum_evalSeries A (coeffBounded_one_of_mem_axisRing A hf) hWρ hρ)
  have hT' : HasSum (F ∘ (Equiv.prodComm (ℕ × ℕ) ℕ)) (∑' x, F x) := (Equiv.hasSum_iff _).mpr hT
  have h2 := HasSum.prod_fiberwise (f := F ∘ (Equiv.prodComm (ℕ × ℕ) ℕ)) hT' (hasSum_lawTripleFamily_over_degree A f X Y)
  have h3 := HasSum.prod_fiberwise
    (f := fun ee : ℕ × ℕ => A.coeff ee.2 (coeffInField A ee.1 f) * Y ^ ee.1 * X ^ ee.2) h2
    (hasSum_coeff_coeffInField_mul_pow_mul_pow A hf hρ hX)
  rw [← hTW]
  exact h3

end BoundedCoefficients
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
