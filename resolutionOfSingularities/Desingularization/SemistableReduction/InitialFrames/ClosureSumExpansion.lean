import Desingularization.SemistableReduction.OrthonormalFrames.TateAlgebraMembership
open scoped Topology
open Filter

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.CompletedCompositum

theorem norm_coeff_le_norm_sum_of_mem_closure {E : Type u} [NormedField E] (R Kc : Subfield E)
    (hKc : (Kc : Set E) = closure (R : Set E)) {d : ℕ} (e : Fin d → E)
    (ho : ∀ c : Fin d → E, (∀ i, c i ∈ R) → ∀ i, ‖c i‖ ≤ ‖∑ i', c i' * e i'‖) :
    ∀ c : Fin d → E, (∀ i, c i ∈ Kc) → ∀ i, ‖c i‖ ≤ ‖∑ i', c i' * e i'‖ := by
  intro c hc i
  have hcl : IsClosed {c : Fin d → E | ‖c i‖ ≤ ‖∑ i', c i' * e i'‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hsub : Set.pi Set.univ (fun _ => (R : Set E)) ⊆
      {c : Fin d → E | ‖c i‖ ≤ ‖∑ i', c i' * e i'‖} :=
    fun c' hc' => ho c' (fun j => hc' j (Set.mem_univ _)) i
  have hmem : c ∈ closure (Set.pi Set.univ (fun _ => (R : Set E))) := by
    rw [closure_pi_set]
    intro j _
    rw [← hKc]
    exact hc j
  exact hcl.closure_subset_iff.mpr hsub hmem

theorem exists_eq_sum_of_mem_closure_of_approx {E : Type u} [NormedField E] [CompleteSpace E] (R Kc : Subfield E)
    (hKc : (Kc : Set E) = closure (R : Set E)) {d : ℕ} (e : Fin d → E)
    (ho : ∀ c : Fin d → E, (∀ i, c i ∈ R) → ∀ i, ‖c i‖ ≤ ‖∑ i', c i' * e i'‖)
    (T : Set E)
    (happ : ∀ z ∈ T, ∀ ε : ℝ, 0 < ε → ∃ c : Fin d → E, (∀ i, c i ∈ R) ∧ ‖z - ∑ i, c i * e i‖ < ε)
    {y : E} (hy : y ∈ closure T) : ∃ c : Fin d → E, (∀ i, c i ∈ Kc) ∧ y = ∑ i, c i * e i := by
  have hseq : ∀ n : ℕ, ∃ c : Fin d → E, (∀ i, c i ∈ R) ∧
      ‖y - ∑ i, c i * e i‖ < 2 * (1 / ((n : ℝ) + 1)) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨z, hzT, hz⟩ := Metric.mem_closure_iff.mp hy _ hpos
    obtain ⟨c, hcR, hc⟩ := happ z hzT _ hpos
    refine ⟨c, hcR, ?_⟩
    rw [dist_eq_norm] at hz
    calc ‖y - ∑ i, c i * e i‖ = ‖(y - z) + (z - ∑ i, c i * e i)‖ := by congr 1; ring
      _ ≤ ‖y - z‖ + ‖z - ∑ i, c i * e i‖ := norm_add_le _ _
      _ < 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := add_lt_add hz hc
      _ = 2 * (1 / ((n : ℝ) + 1)) := by ring
  choose c hcR hc using hseq
  set s : ℕ → E := fun n => ∑ i, c n i * e i with hs_def
  have hs : Tendsto s atTop (𝓝 y) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h0
    rw [norm_sub_rev]
    exact (hc n).le
  have hcau : ∀ i, CauchySeq (fun n => c n i) := by
    intro i
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hs.cauchySeq ε hε
    refine ⟨N, fun a ha b hb => ?_⟩
    have h1 := ho (fun i => c a i - c b i) (fun i => R.sub_mem (hcR a i) (hcR b i)) i
    rw [dist_eq_norm]
    refine lt_of_le_of_lt h1 ?_
    have heq : ∑ i', (c a i' - c b i') * e i' = s a - s b := by
      simp only [hs_def, sub_mul, Finset.sum_sub_distrib]
    rw [heq, ← dist_eq_norm]
    exact hN a ha b hb
  choose l hl using fun i => cauchySeq_tendsto_of_complete (hcau i)
  refine ⟨l, fun i => ?_, ?_⟩
  · rw [← SetLike.mem_coe, hKc]
    exact mem_closure_of_tendsto (hl i) (Eventually.of_forall fun n => hcR n i)
  · have h2 : Tendsto s atTop (𝓝 (∑ i, l i * e i)) :=
      tendsto_finsetSum _ fun i _ => (hl i).mul_const _
    exact tendsto_nhds_unique hs h2

end Desingularization.SemistableReduction.AffinoidFrames.CompletedCompositum
