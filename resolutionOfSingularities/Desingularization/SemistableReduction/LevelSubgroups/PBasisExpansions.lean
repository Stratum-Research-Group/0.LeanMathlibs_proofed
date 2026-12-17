import Desingularization.SemistableReduction.LevelSubgroups.LocalizationClosure
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.ResidueAction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Filter Topology

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [Fact p.Prime] [CharP P p]

lemma exists_eq_sum_basisMonomial_mul_pow_of_norm_le_one (A : Subring P) (hA : IsClosed (A : Set P)) {s : ℕ} (z : Fin s → P)
    (hzA : ∀ i, z i ∈ A) (μ : P) (hμ0 : μ ≠ 0) (hμA : μ ∈ A) (hμi : μ⁻¹ ∈ A) (hμ1 : ‖μ‖ < 1)
    (step : ∀ y ∈ A, ‖y‖ ≤ 1 → ∃ d : (Fin s → Fin p) → P, (∀ I, d I ∈ A ∧ ‖d I‖ ≤ 1) ∧
      ‖y - ∑ I, basisMonomial z I * d I ^ p‖ ≤ ‖μ‖ ^ p)
    (y : P) (hy : y ∈ A) (hy1 : ‖y‖ ≤ 1) :
    ∃ c : (Fin s → Fin p) → P, (∀ I, c I ∈ A) ∧ y = ∑ I, basisMonomial z I * c I ^ p := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  choose d hd hr using step
  have hμp : 0 < ‖μ‖ ^ p := pow_pos (norm_pos_iff.mpr hμ0) p
  have hmonA : ∀ I : Fin s → Fin p, basisMonomial z I ∈ A := fun I =>
    A.prod_mem fun i _ => A.pow_mem (hzA i) _
  let Q := {x : P // x ∈ A ∧ ‖x‖ ≤ 1}
  let nx : Q → Q := fun q => ⟨(q.1 - ∑ I, basisMonomial z I * d q.1 q.2.1 q.2.2 I ^ p) * (μ⁻¹) ^ p, by
    refine ⟨A.mul_mem (A.sub_mem q.2.1 (A.sum_mem fun I _ =>
      A.mul_mem (hmonA I) (A.pow_mem (hd _ _ _ I).1 _))) (A.pow_mem hμi _), ?_⟩
    rw [norm_mul, norm_pow, norm_inv, inv_pow, ← div_eq_mul_inv, div_le_one hμp]
    exact hr _ _ _⟩
  let q : ℕ → Q := fun n => nx^[n] ⟨y, hy, hy1⟩
  have hq : ∀ n, q (n + 1) = nx (q n) := fun n => Function.iterate_succ_apply' nx n _
  have hq0 : (q 0).1 = y := rfl
  let dd : ℕ → (Fin s → Fin p) → P := fun n => d (q n).1 (q n).2.1 (q n).2.2
  have hdd : ∀ n I, dd n I ∈ A ∧ ‖dd n I‖ ≤ 1 := fun n I => hd _ _ _ I
  have hrec : ∀ n, (q n).1 = ∑ I, basisMonomial z I * dd n I ^ p + μ ^ p * (q (n + 1)).1 := by
    intro n
    rw [hq n]
    show _ = _ + μ ^ p * (((q n).1 - ∑ I, basisMonomial z I * dd n I ^ p) * (μ⁻¹) ^ p)
    rw [inv_pow, mul_comm ((q n).1 - _), ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hμ0), one_mul]
    ring
  let S : ℕ → (Fin s → Fin p) → P := fun N I => ∑ n ∈ Finset.range N, μ ^ n * dd n I
  have hinv : ∀ N, y = ∑ I, basisMonomial z I * S N I ^ p + μ ^ (p * N) * (q N).1 := by
    intro N
    induction N with
    | zero => simp [S, zero_pow hp.ne', hq0]
    | succ N ih =>
      have h1 : ∑ I, basisMonomial z I * S (N + 1) I ^ p =
          ∑ I, basisMonomial z I * S N I ^ p + μ ^ (p * N) * ∑ I, basisMonomial z I * dd N I ^ p := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        simp only [S, Finset.sum_range_succ, add_pow_char, mul_pow, ← pow_mul]
        ring
      have h2 : μ ^ (p * (N + 1)) = μ ^ (p * N) * μ ^ p := by rw [mul_add, mul_one, pow_add]
      rw [ih, hrec N]
      linear_combination (-1 : P) * h1 - (q (N + 1)).1 * h2
  have hsm : ∀ I, Summable (fun n => μ ^ n * dd n I) := fun I =>
    Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg μ) hμ1) (fun n => by
      rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right (by positivity) (hdd n I).2)
  refine ⟨fun I => ∑' n, μ ^ n * dd n I, fun I => ?_, ?_⟩
  · exact hA.mem_of_tendsto (hsm I).hasSum.tendsto_sum_nat (Eventually.of_forall fun N =>
      A.sum_mem fun n _ => A.mul_mem (A.pow_mem hμA _) (hdd n I).1)
  · have htail : Tendsto (fun N => μ ^ (p * N) * (q N).1) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun N => (‖μ‖ ^ p) ^ N) (fun N => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one hμp.le (pow_lt_one₀ (norm_nonneg _) hμ1 hp.ne'))
      rw [norm_mul, norm_pow, pow_mul]
      exact mul_le_of_le_one_right (by positivity) (q N).2.2
    have hlim : Tendsto (fun N => ∑ I, basisMonomial z I * S N I ^ p + μ ^ (p * N) * (q N).1) atTop
        (𝓝 (∑ I, basisMonomial z I * (∑' n, μ ^ n * dd n I) ^ p + 0)) :=
      (tendsto_finsetSum _ fun I _ => ((hsm I).hasSum.tendsto_sum_nat.pow p).const_mul _).add htail
    have hc := hlim.congr (fun N => (hinv N).symm)
    rw [add_zero] at hc
    exact tendsto_nhds_unique tendsto_const_nhds hc

lemma exists_eq_sum_basisMonomial_mul_pow (A : Subring P) (hA : IsClosed (A : Set P)) {s : ℕ} (z : Fin s → P)
    (hzA : ∀ i, z i ∈ A) (μ : P) (hμ0 : μ ≠ 0) (hμA : μ ∈ A) (hμi : μ⁻¹ ∈ A) (hμ1 : ‖μ‖ < 1)
    (step : ∀ y ∈ A, ‖y‖ ≤ 1 → ∃ d : (Fin s → Fin p) → P, (∀ I, d I ∈ A ∧ ‖d I‖ ≤ 1) ∧
      ‖y - ∑ I, basisMonomial z I * d I ^ p‖ ≤ ‖μ‖ ^ p)
    (hsc : ∀ r : ℝ, 0 < r → ∃ l ∈ A, l⁻¹ ∈ A ∧ ‖l‖ = r) (y : P) (hy : y ∈ A) :
    ∃ c : (Fin s → Fin p) → P, (∀ I, c I ∈ A) ∧ y = ∑ I, basisMonomial z I * c I ^ p := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨l, hlA, hliA, hl⟩ := hsc (max 1 ‖y‖) (lt_max_of_lt_left one_pos)
  have hl1 : 1 ≤ ‖l‖ := hl ▸ le_max_left _ _
  have hl0 : l ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hlp : 0 < ‖l‖ ^ p := pow_pos (by linarith) p
  obtain ⟨c, hcA, hc⟩ := exists_eq_sum_basisMonomial_mul_pow_of_norm_le_one A hA z hzA μ hμ0 hμA hμi hμ1 step (y * (l⁻¹) ^ p)
    (A.mul_mem hy (A.pow_mem hliA _)) (by
      rw [norm_mul, norm_pow, norm_inv, inv_pow, ← div_eq_mul_inv, div_le_one hlp]
      exact (hl ▸ le_max_right 1 ‖y‖ : ‖y‖ ≤ ‖l‖).trans (le_self_pow₀ hl1 hp.ne'))
  refine ⟨fun I => l * c I, fun I => A.mul_mem hlA (hcA I), ?_⟩
  have : y = (y * (l⁻¹) ^ p) * l ^ p := by
    rw [inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hl0), mul_one]
  rw [this, hc, Finset.sum_mul]
  refine Finset.sum_congr rfl fun I _ => ?_
  ring
end

end Desingularization.SemistableReduction.AnalyticFrames.ResidueAction
