import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.SemistableReductionBlowups.SemistableModelOfDvr
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.SemistableReductionBlowups.Defs
open Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.LineBlowup
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.AffineLine

section
variable {E K : Type u} [Field E] [Field K] [Algebra E K] {vE : Valuation E ℝ≥0} {v : Valuation K ℝ≥0}

theorem linear (h : ∀ a : E, v (algebraMap E K a) = vE a) {u : K} (hu : u ≠ 0) (hρ : ∀ c : E, vE c ≠ v u) {c₀ c₀' : E}
    (f : semistableReductionModel vE (v u) c₀ c₀') (β : E) : semistableReductionFiber vE v u (u + algebraMap E K β) := by
  by_cases hβ : β = 0
  · refine ⟨c₀, c₀', f, -1, ?_⟩
    rw [hβ, map_zero, add_zero, zpow_neg_one, mul_inv_cancel₀ hu]
    exact baseRing.map_one
  have hβ' : algebraMap E K β ≠ 0 := (map_ne_zero (algebraMap E K)).2 hβ
  have hvu : v u ≠ 0 := (Valuation.ne_zero_iff v).2 hu
  rcases lt_or_gt_of_ne (hρ β) with hlt | hgt
  · refine ⟨c₀, β, ⟨hlt, f.2.1, hβ⟩, -1, 1, 1 + algebraMap E K β / u, 1, one_ne_zero,
      Subalgebra.add_mem _ (Subalgebra.one_mem _) (Y_mem u c₀ β), Subalgebra.one_mem _, ?_, map_one v, ?_⟩
    · apply Valuation.map_one_add_of_lt
      rw [map_div₀, h]
      exact (div_lt_one (pos_iff_ne_zero.2 hvu)).2 hlt
    · rw [zpow_neg_one, map_one]
      field_simp
  · refine ⟨β, c₀', ⟨f.1, hgt, f.2.2⟩, 0, β, 1 + u / algebraMap E K β, 1, hβ,
      Subalgebra.add_mem _ (Subalgebra.one_mem _) (X_mem u β c₀'), Subalgebra.one_mem _, ?_, map_one v, ?_⟩
    · apply Valuation.map_one_add_of_lt
      rw [map_div₀, h]
      exact (div_lt_one (lt_of_le_of_lt zero_le hgt)).2 hgt
    · rw [zpow_zero]
      field_simp
      ring

theorem aeval_eq [IsAlgClosed E] (h : ∀ a : E, v (algebraMap E K a) = vE a) {t : K} {α₀ : E} (hu : t - algebraMap E K α₀ ≠ 0)
    (hρ : ∀ c : E, vE c ≠ v (t - algebraMap E K α₀)) {c₀ c₀' : E} (f : semistableReductionModel vE (v (t - algebraMap E K α₀)) c₀ c₀')
    (P : E[X]) (hP : P ≠ 0) : semistableReductionFiber vE v (t - algebraMap E K α₀) (aeval t P) := by
  rw [aeval_eq_prod]
  refine (semistableReductionFiber.const f (leadingCoeff_ne_zero.2 hP)).mul hu (semistableReductionFiber.multiset_prod hu f _ fun y hy => ?_)
  obtain ⟨α, -, rfl⟩ := Multiset.mem_map.1 hy
  have e : t - algebraMap E K α = (t - algebraMap E K α₀) + algebraMap E K (α₀ - α) := by
    rw [map_sub]
    ring
  rw [e]
  exact linear h hu hρ f _

theorem monomial_pos {u : K} (e : E) (m : ℕ) (c c' : E) (hm : vE e * vE c ^ m ≤ 1) (hc : c ≠ 0) :
    algebraMap E K e * u ^ (m : ℤ) ∈ semistableReductionBlowup vE u c c' := by
  have hc' : algebraMap E K c ≠ 0 := (map_ne_zero (algebraMap E K)).2 hc
  have e1 : algebraMap E K e * u ^ (m : ℤ) = algebraMap E K (e * c ^ m) * (u / algebraMap E K c) ^ m := by
    rw [zpow_natCast, map_mul, map_pow, div_pow]
    field_simp
  rw [e1]
  exact Subalgebra.mul_mem _ (C_mem _ (by rw [map_mul, map_pow]; exact hm)) (Subalgebra.pow_mem _ (X_mem u c c') m)

theorem monomial_neg {u : K} (hu : u ≠ 0) (e : E) (m : ℕ) (c c' : E) (hm : vE e ≤ vE c' ^ m) (hc : c' ≠ 0) :
    algebraMap E K e * u ^ (-(m : ℤ)) ∈ semistableReductionBlowup vE u c c' := by
  have hc' : algebraMap E K c' ≠ 0 := (map_ne_zero (algebraMap E K)).2 hc
  have e1 : algebraMap E K e * u ^ (-(m : ℤ)) = algebraMap E K (e / c' ^ m) * (algebraMap E K c' / u) ^ m := by
    rw [zpow_neg, zpow_natCast, map_div₀, map_pow, div_pow]
    field_simp
  rw [e1]
  exact Subalgebra.mul_mem _ (C_mem _ (by rw [map_div₀, map_pow]; exact div_le_one_of_le₀ hm zero_le))
    (Subalgebra.pow_mem _ (Y_mem u c c') m)

end

theorem forall_of_forall_mem : SemistableReductionExistsUniform.{u} := by
  intro E K _ _ _ _ vE v h t hϖ ht hg α₀ hρ y hy
  have hu : t - algebraMap E K α₀ ≠ 0 := sub_ne_zero_of_transcendental ht α₀
  set u : K := t - algebraMap E K α₀ with hudef
  have hvu : v u ≠ 0 := (Valuation.ne_zero_iff v).2 hu
  have hr : 0 < v u := pos_iff_ne_zero.2 hvu
  have h0 := of_true hr hϖ
  by_cases hy0 : y = 0
  · exact h0.mono fun c c' _ _ _ => ⟨1, Subalgebra.one_mem _, map_one v, by rw [hy0, zero_mul]; exact Subalgebra.zero_mem _⟩
  obtain ⟨c₀, c₀', a1, a2, a3, -⟩ := h0.exists
  have f : semistableReductionModel vE (v u) c₀ c₀' := ⟨a3, a1, fun h0 => by rw [h0, map_zero] at a2; exact lt_irrefl _ a2⟩
  obtain ⟨P, Q, hQ, hPQ⟩ := hg y
  have hP0 : P ≠ 0 := by
    intro h0
    apply hy0
    rw [hPQ, h0, map_zero, zero_div]
  have hQ0 : Q ≠ 0 := by
    intro h0
    exact hQ (by rw [h0, map_zero])
  have hq : semistableReductionFiber vE v u y := by
    rw [hPQ, div_eq_mul_inv]
    exact (aeval_eq h hu hρ f P hP0).mul hu (aeval_eq h hu hρ f Q hQ0).inv
  obtain ⟨c₁, c₁', f1, m, e, a, b, he, ha, hb, va, vb, hyb⟩ := hq
  have hval : vE e * v u ^ (-m) ≤ 1 := by
    have h1 := congrArg v hyb
    rw [map_mul, map_mul, map_mul, map_zpow₀, va, vb, mul_one, mul_one, h] at h1
    rw [← h1, mul_assoc, ← zpow_add₀ hvu, add_neg_cancel, zpow_zero, mul_one]
    exact hy
  have hmon := monomial_of_forall hr hρ hϖ (fun e n c c' => c ≠ 0 → c' ≠ 0 → algebraMap E K e * u ^ n ∈ semistableReductionBlowup vE u c c')
    (fun e m c c' hm hc _ => monomial_pos e m c c' hm hc) (fun e m c c' hm _ hc' => monomial_neg hu e m c c' hm hc') e (-m) hval
  have hfin : SemistableReductionCriterion vE (v u) (fun c c' => vE c ≤ vE c₁ ∧ vE c₁' ≤ vE c') :=
    ⟨c₁, c₁', f1.2.1, pos_iff_ne_zero.2 ((Valuation.ne_zero_iff vE).2 f1.2.2), f1.1, fun c c' _ k2 k3 _ => ⟨k2, k3⟩⟩
  refine (hmon.and hfin).mono fun c c' k hc hc' => ?_
  obtain ⟨k1, k2, k3⟩ := k
  have hle := mono_of_le hu f1.ne hc hc' k2 k3
  refine ⟨b, hle hb, vb, ?_⟩
  have e2 : y * b = algebraMap E K e * u ^ (-m) * a := by
    have hz : u ^ m ≠ 0 := _root_.zpow_ne_zero m hu
    rw [zpow_neg]
    field_simp
    linear_combination hyb
  rw [e2]
  exact Subalgebra.mul_mem _ (k1 hc hc') (hle ha)

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.LineBlowup
