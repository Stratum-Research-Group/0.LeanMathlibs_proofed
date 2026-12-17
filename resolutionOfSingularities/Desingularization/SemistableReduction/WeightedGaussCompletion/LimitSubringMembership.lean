import Desingularization.SemistableReduction.WeightedGaussCompletion.LiftedAdditiveSystem
open scoped Topology
open MvPolynomial Filter

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.DescentToLimitSubring
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AdditivePolynomials.PivotBasis

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K1 : Subfield M)

lemma exp_neg_mul_le_one {k τ : ℝ} (hk : 0 ≤ k) (hτ : 0 < τ) : Real.exp (-k * τ) ≤ 1 := by
  exact Real.exp_le_one_iff.2 (by nlinarith)

theorem mem_limitSubring_of_embedding_dist_le (p : ℕ) [CharP M p] (hPairInvariance : ApproxOfEmbeddingPairInvariance.{u} p) {j : ℕ} (z : Fin j → K1)
    (hz1 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) (hz2 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun s => (z s : M)))
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} (hUc : ∀ K : ℕ, {n | K ≤ n} ∈ U)
    {KM : Type u} [NormedField KM] [IsUltrametricDist KM] {RM : Subring (ℕ → M)} {πM : RM →+* KM}
    (hcM : IsGrowthUltralimit (fun _ => M) t U KM RM πM) (x : RM) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (S : ℕ → Set ℕ) (hS : ∀ C, S C ∈ U)
    (hmove : ∀ (C : ℕ) n, n ∈ S C → ∀ Q : IsometricEmbeddingPair M K1,
      ‖Q.ι₁ ((x : ℕ → M) n) - Q.ι₂ ((x : ℕ → M) n)‖ ≤ max θ (Real.exp (-(C : ℝ) * t n))) :
    πM x ∈ limitSubring K1 RM πM := by
  classical
  set θ' := (1 + θ) / 2 with hθ'
  have hθ'1 : θ' < 1 := by linarith
  have hθθ' : θ < θ' := by linarith
  let k : ℕ → ℕ := fun n => Nat.findGreatest (fun C => n ∈ S C) n
  have hkS : ∀ n, k n ≠ 0 → n ∈ S (k n) := fun n hk =>
    Nat.findGreatest_of_ne_zero (P := fun C => n ∈ S C) (n := n) (m := k n) rfl hk
  have hy : ∀ n, ∃ y ∈ K1, ‖y‖ ≤ max ‖(x : ℕ → M) n‖ 1 ∧ (k n ≠ 0 →
      ‖(x : ℕ → M) n - y‖ ≤ max θ' (Real.exp (-((k n : ℝ) - 1) * t n))) := by
    intro n
    by_cases hk : k n = 0
    · exact ⟨0, K1.zero_mem, by simp, fun h => absurd hk h⟩
    have hk1 : (1 : ℝ) ≤ k n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
    have hlt : max θ (Real.exp (-(k n : ℝ) * t n)) <
        max θ' (Real.exp (-((k n : ℝ) - 1) * t n)) := by
      refine max_lt (lt_max_of_lt_left hθθ') (lt_max_of_lt_right ?_)
      exact Real.exp_lt_exp.2 (by nlinarith [hcM.tpos n])
    obtain ⟨y, hyK, hle⟩ := exists_approx_of_forall_norm_fst_sub_snd_le K1 p hPairInvariance z hz1 hz2 _ (le_max_of_le_left hθ0) hlt
      (hmove (k n) n (hkS n hk))
    have hle1 : ‖(x : ℕ → M) n - y‖ ≤ 1 :=
      hle.trans (max_le hθ'1.le (exp_neg_mul_le_one (by linarith) (hcM.tpos n)))
    refine ⟨y, hyK, ?_, fun _ => hle⟩
    have : y = (x : ℕ → M) n - ((x : ℕ → M) n - y) := by ring
    rw [this]
    exact (norm_sub_le_max_of_ultrametric _ _).trans (max_le_max le_rfl hle1)
  choose y hyK hyb hyc using hy
  obtain ⟨C₀, hC₀⟩ := (hcM.mem (x : ℕ → M)).1 x.2
  have hyB : ∀ n, ‖y n‖ ≤ Real.exp (|C₀| * t n) := fun n =>
    (hyb n).trans (max_le ((hC₀ n).trans (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (le_abs_self _) (hcM.tpos n).le)))
      (Real.one_le_exp (mul_nonneg (abs_nonneg _) (hcM.tpos n).le)))
  let ys : RM := ofExpBound hcM y _ hyB
  have hys : ys ∈ subfieldSequences K1 RM := fun n => hyK n
  refine ⟨ys, hys, ?_⟩
  rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero]
  refine le_antisymm ?_ (norm_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  obtain ⟨K, hK⟩ : ∃ K : ℕ, Real.exp (-(K : ℝ)) ≤ ε := by
    refine ⟨⌈-Real.log ε⌉₊, ?_⟩
    calc Real.exp (-(⌈-Real.log ε⌉₊ : ℝ)) ≤ Real.exp (Real.log ε) :=
          Real.exp_le_exp.2 (by linarith [Nat.le_ceil (-Real.log ε)])
      _ = ε := Real.exp_log hε
  have hθt : Tendsto (fun n => θ' ^ (1 / t n)) U (𝓝 0) :=
    (tendsto_rpow_atTop_of_base_lt_one θ' (by linarith) hθ'1).comp
      (tendsto_one_div_atTop hcM.tpos hcM.t0)
  have hev1 := (tendsto_order.1 hθt).2 ε hε
  refine le_of_tendsto (hcM.lim (ys - x)) ?_
  filter_upwards [hev1, hS (K + 1), hUc (K + 1)] with n h1 h2 h3
  have hkn : K + 1 ≤ k n := Nat.le_findGreatest h3 h2
  have hk0 : k n ≠ 0 := by omega
  have hd := hyc n hk0
  have htn := hcM.tpos n
  have hnorm : ‖((ys - x : RM) : ℕ → M) n‖ = ‖(x : ℕ → M) n - y n‖ := by
    rw [norm_sub_rev]; rfl
  rw [hnorm]
  have hKk : (K : ℝ) ≤ (k n : ℝ) - 1 := by
    have : ((K + 1 : ℕ) : ℝ) ≤ k n := by exact_mod_cast hkn
    push_cast at this; linarith
  rcases le_max_iff.1 hd with h | h
  · exact (Real.rpow_le_rpow (norm_nonneg _) h (by positivity)).trans h1.le
  · have h' : ‖(x : ℕ → M) n - y n‖ ≤ Real.exp (-(K : ℝ) * t n) :=
      h.trans (Real.exp_le_exp.2 (by nlinarith))
    refine (Real.rpow_le_rpow (norm_nonneg _) h' (by positivity)).trans ?_
    rw [← Real.exp_mul, mul_assoc, mul_one_div_cancel htn.ne', mul_one]
    exact hK

end
end Desingularization.SemistableReduction.AdditivePolynomials.DescentToLimitSubring
