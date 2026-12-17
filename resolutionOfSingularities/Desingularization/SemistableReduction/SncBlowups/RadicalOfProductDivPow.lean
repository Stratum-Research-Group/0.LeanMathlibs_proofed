import Desingularization.SemistableReduction.SncBlowups.LocalizationAtUnitsOf
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartBlowupSnc
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem div_pow_mem_nonUnits {ξ : Subalgebra k K} {f j : K} (hf : f ∈ Desingularization.LogRegularModels.nonUnits ξ) (hj : Desingularization.LogRegularModels.IsUnitIn ξ j) (n : ℕ) :
    f / j ^ n ∈ Desingularization.LogRegularModels.nonUnits ξ := by
  rw [div_eq_mul_inv, mul_comm]
  exact mul_mem_nonUnits (isUnitIn_inv (isUnitIn_pow hj n)).1 hf

theorem isUnitIn_one_sub_of_mem_nonUnits {B ξ : Subalgebra k K} (hB : IsLocalSubalgebra B) (hBξ : B ≤ ξ) {p : K} (hpB : p ∈ B)
    (hpN : p ∈ Desingularization.LogRegularModels.nonUnits ξ) : Desingularization.LogRegularModels.IsUnitIn B (1 - p) := isUnitIn_sub_of_mem_nonUnits hB hBξ (isUnitIn_one B) hpN hpB

theorem div_mem_of_isUnitIn_of_sub_mul_mem_nonUnits {O ξ B : Subalgebra k K} (hBl : IsLocalSubalgebra B) (hBξ : B ≤ ξ) (hOB : O ≤ B) {φ j : K}
    (hφO : φ ∈ O) (hφ0 : φ ≠ 0) (hjO : j ∈ O) (hj : Desingularization.LogRegularModels.IsUnitIn ξ j) {e : ℕ} (he : 1 ≤ e)
    (hjφ : ∃ u ∈ O, j - φ * u ∈ Desingularization.LogRegularModels.nonUnits ξ) (hI : ∀ f ∈ O, f ∈ Desingularization.LogRegularModels.nonUnits ξ → f / j ^ (2 * e) ∈ B) :
    j / φ ∈ B := by
  obtain ⟨u, huO, hiN⟩ := hjφ
  have hiO : j - φ * u ∈ O := O.sub_mem hjO (O.mul_mem hφO huO)
  set z := (j - φ * u) / j ^ (2 * e) with hz
  have hzB : z ∈ B := hI _ hiO hiN
  have hzN : z ∈ Desingularization.LogRegularModels.nonUnits ξ := div_pow_mem_nonUnits hiN hj _
  obtain ⟨m, hm⟩ : ∃ m, 2 * e = m + 1 := ⟨2 * e - 1, by omega⟩
  have hpB : j ^ m * z ∈ B := B.mul_mem (B.pow_mem (hOB hjO) m) hzB
  have hpN : j ^ m * z ∈ Desingularization.LogRegularModels.nonUnits ξ := mul_mem_nonUnits (ξ.pow_mem hj.1 m) hzN
  have hv := isUnitIn_one_sub_of_mem_nonUnits hBl hBξ hpB hpN
  have e1 : j / φ = u * (1 - j ^ m * z)⁻¹ := by
    have hj0 := hj.2.1
    have hv0 := hv.2.1
    rw [eq_mul_inv_iff_mul_eq₀ hv0, hz, hm]
    field_simp
    ring
  rw [e1]
  exact B.mul_mem (hOB huO) hv.2.2

theorem prod_eq_pow_mul_prod_div {r : ℕ} (x : Fin r → K) {t : K} (ht : t ≠ 0) :
    ∏ i, x i = t ^ r * ∏ i, (x i / t) := by
  have : ∀ i, x i = t * (x i / t) := fun i => by rw [mul_div_cancel₀ _ ht]
  conv_lhs => rw [Finset.prod_congr rfl (fun i _ => this i)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem radical_eq_radical_mul_prod_div_pow {O ξ B : Subalgebra k K} (hξl : IsLocalSubalgebra ξ) (hBl : IsLocalSubalgebra B) (hBξ : B ≤ ξ) (hOB : O ≤ B)
    (hOξ : O ≤ ξ) {φ j p : K} (hφO : φ ∈ O) (hφ0 : φ ≠ 0) (hj : Desingularization.LogRegularModels.IsUnitIn ξ j) (hjB : j ∈ B) (hpO : p ∈ O) (hpφ : p ∈ Desingularization.LogRegularModels.radical O {φ})
    {r : ℕ} (x : Fin r → K) (hpx : ∀ i, p ∈ Desingularization.LogRegularModels.radical O {x i}) {n3 : ℕ} (hx'' : ∀ i, x i / j ^ n3 ∈ B)
    (hw : j / φ ∈ B) {n0 : ℕ} (hφj : φ ^ n0 / j ∈ B) {e t2 : ℕ} (ht2 : t2 ≤ 2 * e)
    (hI : ∀ f ∈ O, f ∈ Desingularization.LogRegularModels.nonUnits ξ → f / j ^ (2 * e) ∈ B)
    (hc : φ ^ t2 ∈ Desingularization.LogRegularModels.spanIn O ({a | a ∈ O ∧ a * ∏ i, x i ∈ Desingularization.LogRegularModels.radical O {p}} ∪ {f | f ∈ O ∧ f ∈ Desingularization.LogRegularModels.nonUnits ξ})) :
    Desingularization.LogRegularModels.radical B {p} = Desingularization.LogRegularModels.radical B {φ * ∏ i, x i / j ^ n3} := by
  have hj0 := hj.2.1
  have hpB : p ∈ B := hOB hpO
  have hX : ∏ i, x i = (j ^ n3) ^ r * ∏ i, x i / j ^ n3 := prod_eq_pow_mul_prod_div x (pow_ne_zero n3 hj0)
  have hX''B : (∏ i, x i / j ^ n3) ∈ B := Subalgebra.prod_mem _ fun i _ => hx'' i
  have hqB : φ * ∏ i, x i / j ^ n3 ∈ B := B.mul_mem (hOB hφO) hX''B
  have h1 : p ∈ Desingularization.LogRegularModels.radical B {φ * ∏ i, x i / j ^ n3} := by
    obtain ⟨_, a, c, hc', hac⟩ := mem_radical_singleton.1 hpφ
    have hb : ∀ i, ∃ b : ℕ, ∃ ci ∈ O, p ^ b = ci * x i := fun i => (mem_radical_singleton.1 (hpx i)).2
    choose b ci hci hbi using hb
    refine mem_radical_singleton.2 ⟨hpB, a + ∑ i, b i, c * (∏ i, ci i) * (j ^ n3) ^ r,
      B.mul_mem (B.mul_mem (hOB hc') (Subalgebra.prod_mem _ fun i _ => hOB (hci i)))
        (B.pow_mem (B.pow_mem hjB _) _), ?_⟩
    rw [pow_add, ← Finset.prod_pow_eq_pow_sum, hac, Finset.prod_congr rfl (fun i _ => hbi i),
      Finset.prod_mul_distrib, hX]
    ring
  have h2 : φ * ∏ i, x i / j ^ n3 ∈ Desingularization.LogRegularModels.radical B {p} := by
    unfold Desingularization.LogRegularModels.spanIn at hc
    rw [SetLike.mem_coe, Submodule.span_union, Submodule.mem_sup] at hc
    have hεrad' : ∀ a ∈ Submodule.span O {a | a ∈ O ∧ a * ∏ i, x i ∈ Desingularization.LogRegularModels.radical O {p}}, a * ∏ i, x i ∈ Desingularization.LogRegularModels.radical O {p} := by
      intro a hε
      induction hε using Submodule.span_induction with
      | mem a ha => exact ha.2
      | zero => rw [zero_mul]; exact mem_radical_singleton.2 ⟨O.zero_mem, 1, 0, O.zero_mem, by simp⟩
      | add a b _ _ ha hb => rw [add_mul]; exact add_mem_radical hpO ha hb
      | smul c a _ ha => rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc]; exact mul_mem_radical hpO c.2 ha
    obtain ⟨ε0, hε, i0, hi, hsum⟩ := hc
    have hεrad := hεrad' ε0 hε
    have hi' := (mem_nonUnitSpan hξl hOξ).1 hi
    have hz0B : i0 / j ^ (2 * e) ∈ B := hI i0 hi'.1 hi'.2
    have hz0N : i0 / j ^ (2 * e) ∈ Desingularization.LogRegularModels.nonUnits ξ := div_pow_mem_nonUnits hi'.2 hj _
    obtain ⟨d, hd⟩ : ∃ d, 2 * e = t2 + d := ⟨2 * e - t2, by omega⟩
    have hp0B : φ ^ d * (j / φ) ^ (2 * e) * (i0 / j ^ (2 * e)) ∈ B :=
      B.mul_mem (B.mul_mem (B.pow_mem (hOB hφO) d) (B.pow_mem hw _)) hz0B
    have hp0N : φ ^ d * (j / φ) ^ (2 * e) * (i0 / j ^ (2 * e)) ∈ Desingularization.LogRegularModels.nonUnits ξ :=
      mul_mem_nonUnits (hBξ (B.mul_mem (B.pow_mem (hOB hφO) d) (B.pow_mem hw _))) hz0N
    have hv := isUnitIn_one_sub_of_mem_nonUnits hBl hBξ hp0B hp0N
    have key : φ ^ t2 * (1 - φ ^ d * (j / φ) ^ (2 * e) * (i0 / j ^ (2 * e))) = ε0 := by
      have hjpow : (j / φ) ^ (2 * e) * φ ^ t2 * φ ^ d = j ^ (2 * e) := by
        rw [mul_assoc, ← pow_add, ← hd, ← mul_pow, div_mul_cancel₀ _ hφ0]
      have hi0 : i0 / j ^ (2 * e) * j ^ (2 * e) = i0 := div_mul_cancel₀ _ (pow_ne_zero _ hj0)
      linear_combination -hsum - hi0 - (i0 / j ^ (2 * e)) * hjpow
    have hφX : φ ^ t2 * ∏ i, x i ∈ Desingularization.LogRegularModels.radical B {p} := by
      have e1 : φ ^ t2 * ∏ i, x i = (1 - φ ^ d * (j / φ) ^ (2 * e) * (i0 / j ^ (2 * e)))⁻¹ *
          (ε0 * ∏ i, x i) := by
        rw [← key]
        generalize (1 - φ ^ d * (j / φ) ^ (2 * e) * (i0 / j ^ (2 * e))) = v at hv ⊢
        rw [mul_comm (φ ^ t2) v, mul_assoc v, inv_mul_cancel_left₀ hv.2.1]
      rw [e1]
      exact mul_mem_radical hpB hv.2.2 (radical_mono hOB hεrad)
    have hY : ((φ ^ n0 / j) ^ n3) ^ r * (φ ^ t2 * ∏ i, x i) =
        φ ^ (t2 + n0 * n3 * r) * ∏ i, x i / j ^ n3 := by
      rw [hX, pow_add, pow_mul, pow_mul]
      have : (φ ^ n0 / j) ^ n3 * j ^ n3 = (φ ^ n0) ^ n3 := by rw [← mul_pow, div_mul_cancel₀ _ hj0]
      rw [← this, mul_pow]
      ring
    have h3 : φ ^ (t2 + n0 * n3 * r) * ∏ i, x i / j ^ n3 ∈ Desingularization.LogRegularModels.radical B {p} := by
      rw [← hY]
      exact mul_mem_radical hpB (B.pow_mem (B.pow_mem hφj _) _) hφX
    refine mem_radical_of_pow_mem hqB (n := t2 + n0 * n3 * r + 1) ?_
    have e2 : (φ * ∏ i, x i / j ^ n3) ^ (t2 + n0 * n3 * r + 1) =
        (φ * (∏ i, x i / j ^ n3) ^ (t2 + n0 * n3 * r)) * (φ ^ (t2 + n0 * n3 * r) * ∏ i, x i / j ^ n3) := by
      rw [mul_pow, pow_succ, pow_succ]
      ring
    rw [e2]
    exact mul_mem_radical hpB (B.mul_mem (hOB hφO) (B.pow_mem hX''B _)) h3
  exact radical_singleton_eq h1 h2

end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartBlowupSnc
