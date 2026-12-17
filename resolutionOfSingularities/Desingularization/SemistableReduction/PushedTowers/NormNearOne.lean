import Desingularization.SemistableReduction.StableCharts.MonomialNormalizedCoeff
import Desingularization.SemistableReduction.PushedTowers.NearlyInvariantElements
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
namespace UnitBallNormLemmas
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_le_one_of_norm_sub_one_lt_one {x : Ω} (hx : ‖x - 1‖ < 1) : ‖x‖ ≤ 1 := by
  have h := IsUltrametricDist.norm_add_le_max (x - 1) 1
  rw [sub_add_cancel, norm_one] at h
  exact h.trans (max_le hx.le le_rfl)

theorem norm_eq_one_of_norm_sub_one_lt_one {x : Ω} (hx : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have := NearlyInvariantElements.norm_eq_of_norm_sub_lt_norm (x := (1 : Ω)) (y := x) (by rw [norm_one]; exact hx)
  rw [this, norm_one]

theorem ne_zero_of_norm_sub_one_lt_one {x : Ω} (hx : ‖x - 1‖ < 1) : x ≠ 0 := by
  intro h
  have := norm_eq_one_of_norm_sub_one_lt_one hx
  rw [h, norm_zero] at this
  exact zero_ne_one this

theorem norm_mul_sub_one_lt_one {x y : Ω} (hx : ‖x - 1‖ < 1) (hy : ‖y - 1‖ < 1) : ‖x * y - 1‖ < 1 := by
  have e : x * y - 1 = x * (y - 1) + (x - 1) := by ring
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ hx)
  rw [norm_mul]
  calc ‖x‖ * ‖y - 1‖ ≤ 1 * ‖y - 1‖ :=
        mul_le_mul_of_nonneg_right (norm_le_one_of_norm_sub_one_lt_one hx) (norm_nonneg _)
    _ < 1 := by rw [one_mul]; exact hy

theorem norm_inv_sub_one_lt_one {x : Ω} (hx : ‖x - 1‖ < 1) : ‖x⁻¹ - 1‖ < 1 := by
  have h0 := ne_zero_of_norm_sub_one_lt_one hx
  have e : x⁻¹ - 1 = -(x - 1) * x⁻¹ := by field_simp; ring
  rw [e, norm_mul, norm_neg, norm_inv, norm_eq_one_of_norm_sub_one_lt_one hx, inv_one, mul_one]
  exact hx

theorem norm_one_sub_one_lt_one : ‖(1 : Ω) - 1‖ < 1 := by
  rw [sub_self, norm_zero]
  exact zero_lt_one

theorem norm_pow_sub_one_lt_one {x : Ω} (hx : ‖x - 1‖ < 1) (n : ℕ) : ‖x ^ n - 1‖ < 1 := by
  induction n with
  | zero => rw [pow_zero]; exact norm_one_sub_one_lt_one
  | succ n ih => rw [pow_succ]; exact norm_mul_sub_one_lt_one ih hx

theorem norm_prod_sub_one_lt_one {ι : Type*} (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, ‖f i - 1‖ < 1) : ‖(∏ i ∈ s, f i) - 1‖ < 1 :=
  Finset.prod_induction f (fun y => ‖y - 1‖ < 1) (fun _ _ => norm_mul_sub_one_lt_one) norm_one_sub_one_lt_one h

theorem norm_div_sub_one_lt_one_of_norm_sub_lt {y x : Ω} (hx : x ≠ 0) (h : ‖y - x‖ < ‖x‖) : ‖y / x - 1‖ < 1 := by
  rw [div_sub_one hx, norm_div]
  exact (div_lt_one (norm_pos_iff.2 hx)).2 h

theorem norm_sub_lt_norm_of_eq_mul {y x r : Ω} (hx : x ≠ 0) (hy : y = x * r) (hr : ‖r - 1‖ < 1) : ‖y - x‖ < ‖x‖ := by
  have e : y - x = x * (r - 1) := by rw [hy]; ring
  rw [e, norm_mul]
  calc ‖x‖ * ‖r - 1‖ < ‖x‖ * 1 := mul_lt_mul_of_pos_left hr (norm_pos_iff.2 hx)
    _ = ‖x‖ := mul_one _

theorem norm_sub_lt_norm_of_inUnitBall_isMonomial {L : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) L) {π : C.R →ₐ[k] Ω}
    (hπ : InUnitBall (normValuation Ω) C.R C.x π) (f : C.R) (hf : C.IsMonomial (f : Ω)) : ‖π f - f‖ < ‖(f : Ω)‖ := by
  obtain ⟨e, he, hw, a, hga⟩ := hf
  let pos : Fin C.r → ℕ := fun i => (a i).toNat
  let neg : Fin C.r → ℕ := fun i => (-a i).toNat
  let X : Fin C.r → C.R := fun i => ⟨C.x i, (C.x_mem i).1⟩
  let E : C.R := ⟨e, he⟩
  have hx0 : ∀ i, C.x i ≠ 0 := C.valIndep.1
  have hE1 : ‖(e : Ω)‖ = 1 := by
    have : ‖e‖₊ = 1 := hw
    rw [← coe_nnnorm, this, NNReal.coe_one]
  have he0 : e ≠ 0 := by
    intro h
    rw [h, norm_zero] at hE1
    exact zero_ne_one hE1
  have hkey : (f : Ω) * ∏ i, C.x i ^ neg i = e * ∏ i, C.x i ^ pos i := by
    rw [hga, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hx0 i)]
    congr 1
    have := Int.toNat_sub_toNat_neg (a i)
    simp only [pos, neg]
    omega
  have hkeyR : f * ∏ i, X i ^ neg i = E * ∏ i, X i ^ pos i := by
    apply Subtype.ext
    push_cast
    exact hkey
  have hπk := congrArg π hkeyR
  simp only [map_mul, map_prod, map_pow] at hπk
  obtain ⟨r, hr, hrn⟩ : ∃ r : Fin C.r → Ω, (∀ i, π (X i) = C.x i * r i) ∧ ∀ i, ‖r i - 1‖ < 1 :=
    ⟨fun i => π (X i) / C.x i, fun i => by rw [mul_div_cancel₀ _ (hx0 i)],
      fun i => norm_div_sub_one_lt_one_of_norm_sub_lt (hx0 i) (ScaledCoeffsInChartIffBall.norm_sub_lt_and_norm_eq_of_inUnitBall C hπ i (X i) rfl).1⟩
  obtain ⟨rE, hrE, hrEn⟩ : ∃ rE : Ω, π E = e * rE ∧ ‖rE - 1‖ < 1 := by
    refine ⟨π E / e, by rw [mul_div_cancel₀ _ he0], norm_div_sub_one_lt_one_of_norm_sub_lt he0 ?_⟩
    have h1 : ‖π E - E‖₊ < 1 := hπ.1 E
    rw [hE1]
    exact_mod_cast h1
  simp only [hr, hrE, mul_pow, Finset.prod_mul_distrib] at hπk
  set P := ∏ i, C.x i ^ neg i
  set Pp := ∏ i, C.x i ^ pos i
  set Rn := ∏ i, r i ^ neg i
  set Rp := ∏ i, r i ^ pos i
  have hRn : ‖Rn - 1‖ < 1 := norm_prod_sub_one_lt_one _ _ (fun i _ => norm_pow_sub_one_lt_one (hrn i) _)
  have hRp : ‖Rp - 1‖ < 1 := norm_prod_sub_one_lt_one _ _ (fun i _ => norm_pow_sub_one_lt_one (hrn i) _)
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 (fun i _ => pow_ne_zero _ (hx0 i))
  have h2 : π f * Rn * P = rE * Rp * f * P := by linear_combination hπk - rE * Rp * hkey
  have h3 : π f * Rn = rE * Rp * f := mul_right_cancel₀ hP h2
  have hRn0 := ne_zero_of_norm_sub_one_lt_one hRn
  have hf0 : (f : Ω) ≠ 0 := by
    rw [hga]
    exact mul_ne_zero he0 (Finset.prod_ne_zero_iff.2 (fun i _ => zpow_ne_zero _ (hx0 i)))
  refine norm_sub_lt_norm_of_eq_mul hf0 (r := rE * Rp * Rn⁻¹) ?_ (norm_mul_sub_one_lt_one (norm_mul_sub_one_lt_one hrEn hRp) (norm_inv_sub_one_lt_one hRn))
  field_simp
  linear_combination h3

end UnitBallNormLemmas
end Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum
