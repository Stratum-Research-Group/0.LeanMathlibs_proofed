import Desingularization.SemistableReduction.StableCharts.PushVariableNorms
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
namespace GenericBallPoints
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_add_le_max (x y : Ω) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  have := IsUltrametricDist.isNonarchimedean_norm (R := Ω) x y; simp only at this; exact this

theorem norm_eq_one_of_norm_sub_one_lt_one {b : Ω} (h : ‖b - 1‖ < 1) : ‖b‖ = 1 := by
  have h' : normValuation Ω (b - 1) < normValuation Ω 1 := by change ‖b - 1‖₊ < ‖(1 : Ω)‖₊; rw [nnnorm_one]; exact_mod_cast h
  have := Valuation.map_eq_of_sub_lt (normValuation Ω) h'
  change ‖b‖₊ = ‖(1 : Ω)‖₊ at this; rw [nnnorm_one] at this
  have h2 := congrArg (fun x : ℝ≥0 => (x : ℝ)) this; simpa using h2

theorem norm_mul_sub_one_lt_one {a b : Ω} (ha : ‖a - 1‖ < 1) (hb : ‖b - 1‖ < 1) : ‖a * b - 1‖ < 1 := by
  have e : a * b - 1 = (a - 1) * b + (b - 1) := by ring
  rw [e]
  refine lt_of_le_of_lt (norm_add_le_max _ _) (max_lt ?_ hb)
  rw [norm_mul, norm_eq_one_of_norm_sub_one_lt_one hb, mul_one]; exact ha

theorem norm_inv_sub_one_lt_one {a : Ω} (ha : ‖a - 1‖ < 1) : ‖a⁻¹ - 1‖ < 1 := by
  have hn := norm_eq_one_of_norm_sub_one_lt_one ha
  have a0 : a ≠ 0 := by intro h; rw [h, norm_zero] at hn; exact zero_ne_one hn
  have e : a⁻¹ - 1 = (1 - a) / a := by field_simp
  rw [e, norm_div, hn, div_one, norm_sub_rev]; exact ha

theorem norm_prod_sub_one_lt_one {ι : Type*} (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, ‖f i - 1‖ < 1) : ‖(∏ i ∈ s, f i) - 1‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    exact norm_mul_sub_one_lt_one (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem norm_pow_sub_one_lt_one {a : Ω} (ha : ‖a - 1‖ < 1) (n : ℕ) : ‖a ^ n - 1‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact norm_mul_sub_one_lt_one ih ha

theorem norm_sub_lt_norm_of_isMonomial {K' : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) K') (B : Subalgebra k Ω) (hR : C.R ≤ B)
    (π π' : B →ₐ[k] Ω) (hc : ∀ f : B, (f : Ω) ∈ C.R → ‖(f : Ω)‖ = 1 → ‖π' f - π f‖ < ‖π f‖)
    (hx : ∀ i (f : B), (f : Ω) = C.x i → ‖π' f - π f‖ < ‖π f‖) (μ : B) (hμ : C.IsMonomial (μ : Ω)) :
    ‖π' μ - π μ‖ < ‖π μ‖ := by
  have U1 : ∀ f : B, ‖π' f - π f‖ < ‖π f‖ → π f ≠ 0 ∧ ‖π' f / π f - 1‖ < 1 := by
    intro f hf
    have h0 : π f ≠ 0 := by intro h; rw [h, norm_zero] at hf; exact (not_lt.mpr (norm_nonneg _)) hf
    refine ⟨h0, ?_⟩
    have e : π' f / π f - 1 = (π' f - π f) / π f := by field_simp
    rw [e, norm_div, div_lt_one (norm_pos_iff.mpr h0)]; exact hf
  obtain ⟨e, he, we, c, hc'⟩ := hμ
  have hx0 : ∀ i, C.x i ≠ 0 := C.valIndep.1
  let xs : Fin C.r → B := fun i => ⟨C.x i, hR (C.x_mem i).1⟩
  let es : B := ⟨e, hR he⟩
  let pos : B := ∏ i, xs i ^ (c i).toNat
  let neg : B := ∏ i, xs i ^ (-c i).toNat
  have key : ∀ i, C.x i ^ c i * C.x i ^ (-c i).toNat = C.x i ^ (c i).toNat := by
    intro i
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hx0 i)]
    congr 1; omega
  have iden : μ * neg = es * pos := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul]
    have hpos : (pos : Ω) = ∏ i, C.x i ^ (c i).toNat := by simp [pos, xs]
    have hneg : (neg : Ω) = ∏ i, C.x i ^ (-c i).toNat := by simp [neg, xs]
    rw [hc', hneg, hpos, mul_assoc, ← Finset.prod_mul_distrib]
    simp only [key]; rfl
  have wes : ‖(es : Ω)‖ = 1 := by
    change ‖e‖₊ = 1 at we; have h2 := congrArg (fun x : ℝ≥0 => (x : ℝ)) we; simpa [es] using h2
  obtain ⟨e0, ue⟩ := U1 es (hc es he wes)
  have ux : ∀ i, π (xs i) ≠ 0 ∧ ‖π' (xs i) / π (xs i) - 1‖ < 1 := fun i => U1 (xs i) (hx i (xs i) rfl)
  have rpos : π' pos / π pos = ∏ i, (π' (xs i) / π (xs i)) ^ (c i).toNat := by
    simp only [pos, map_prod, map_pow, ← Finset.prod_div_distrib, div_pow]
  have rneg : π' neg / π neg = ∏ i, (π' (xs i) / π (xs i)) ^ (-c i).toNat := by
    simp only [neg, map_prod, map_pow, ← Finset.prod_div_distrib, div_pow]
  have upos : ‖π' pos / π pos - 1‖ < 1 := by
    rw [rpos]; exact norm_prod_sub_one_lt_one _ _ fun i _ => norm_pow_sub_one_lt_one (ux i).2 _
  have uneg : ‖π' neg / π neg - 1‖ < 1 := by
    rw [rneg]; exact norm_prod_sub_one_lt_one _ _ fun i _ => norm_pow_sub_one_lt_one (ux i).2 _
  have pneg0 : π neg ≠ 0 := by
    simp only [neg, map_prod, map_pow]; exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (ux i).1
  have ppos0 : π pos ≠ 0 := by
    simp only [pos, map_prod, map_pow]; exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (ux i).1
  have i1 : π μ * π neg = π es * π pos := by rw [← map_mul, ← map_mul, iden]
  have i2 : π' μ * π' neg = π' es * π' pos := by rw [← map_mul, ← map_mul, iden]
  have pμ0 : π μ ≠ 0 := by
    intro h; rw [h, zero_mul] at i1; exact mul_ne_zero e0 ppos0 i1.symm
  have ratio : π' μ / π μ = (π' es / π es) * (π' pos / π pos) * (π' neg / π neg)⁻¹ := by
    have hn' : π' neg ≠ 0 := by
      intro h; rw [h, zero_div, zero_sub, norm_neg, norm_one] at uneg
      exact lt_irrefl _ uneg
    field_simp
    linear_combination (π es * π pos) * i2 - (π' es * π' pos) * i1
  have ur : ‖π' μ / π μ - 1‖ < 1 := by rw [ratio]; exact norm_mul_sub_one_lt_one (norm_mul_sub_one_lt_one ue upos) (norm_inv_sub_one_lt_one uneg)
  have e3 : π' μ - π μ = (π' μ / π μ - 1) * π μ := by field_simp
  rw [e3, norm_mul]
  have := norm_pos_iff.mpr pμ0
  nlinarith [norm_nonneg (π' μ / π μ - 1)]

end GenericBallPoints
end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
