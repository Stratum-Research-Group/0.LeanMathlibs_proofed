import Desingularization.SemistableReduction.InitialFrames.TateEvaluationMembership
open MvPowerSeries Filter Topology

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.FrameExtension
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AffinoidFrames

set_option synthInstance.maxHeartbeats 400000 in
theorem memTateAlgebra_of_mem_of_decomposition {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E]
    (K' : Subfield E) (hK' : IsClosed (K' : Set E)) (A : Subring E) (hA : IsClosed (A : Set E))
    {M m s : ℕ} (x : Fin M → E) (w : Fin m → E) (b b' : Fin s → E)
    (hx : ∀ a, ‖x a‖ ≤ 1) (hxA : ∀ a, x a ∈ A) (hKA : ∀ c ∈ K', c ∈ A)
    (hw : ∀ l, MemTateAlgebra K' x 1 (w l)) (hb' : ∀ i, MemTateAlgebra K' x 1 (b' i))
    (hbA : ∀ i, b i ∈ A) (hbb : ∀ i, ‖b i - b' i‖ < 1)
    (hdec : ∀ y ∈ A, ∃ c : Fin s → E, (∀ i, MemTateAlgebra K' w ‖y‖ (c i)) ∧ y = ∑ i, c i * b i) :
    ∀ y ∈ A, MemTateAlgebra K' x ‖y‖ y := by
  classical
  have : CompleteSpace ↥K' := hK'.completeSpace_coe
  have hφ : ∀ c : ↥K', ‖K'.subtype c‖ ≤ ‖c‖ := fun c => le_rfl
  have h1 : ‖(1 : E)‖ ≤ 1 := by rw [norm_one]
  choose fw hfw hfw' using fun l => exists_tateEval_eq_of_memTateAlgebra K' x (hw l)
  choose fb hfb hfb' using fun i => exists_tateEval_eq_of_memTateAlgebra K' x (hb' i)
  obtain ⟨δ, hδ0, hδ1, hδ⟩ : ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧ ∀ i, ‖b i - b' i‖ ≤ δ := by
    rcases isEmpty_or_nonempty (Fin s) with hs | hs
    · exact ⟨0, le_rfl, zero_lt_one, fun i => isEmptyElim i⟩
    · obtain ⟨i0, hi0⟩ := Finite.exists_max (fun i => ‖b i - b' i‖)
      exact ⟨_, norm_nonneg _, hbb i0, hi0⟩
  have hmem : ∀ f, tateEval K'.subtype x f ∈ A := tateEval_mem_subring K' x hx A hA hxA hKA
  have hstep : ∀ a : A, ∃ f : TateAlgebra (Fin M) ↥K', ‖f‖ ≤ ‖(a : E)‖ ∧
      ‖(a : E) - tateEval K'.subtype x f‖ ≤ δ * ‖(a : E)‖ := by
    intro a
    obtain ⟨c, hc, hca⟩ := hdec a a.2
    choose fc hfc hfc' using fun i => exists_tateEval_eq_of_memTateAlgebra_comp K' hK' x hx w fw hfw hfw' (hc i)
    refine ⟨∑ i, fc i * fb i, ?_, ?_⟩
    · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
      calc ‖fc i * fb i‖ ≤ ‖fc i‖ * ‖fb i‖ := norm_mul_le _ _
        _ ≤ ‖(a : E)‖ * 1 := mul_le_mul (hfc i) (hfb i) (norm_nonneg _) (norm_nonneg _)
        _ = ‖(a : E)‖ := mul_one _
    · have hev : tateEval K'.subtype x (∑ i, fc i * fb i) = ∑ i, c i * b' i := by
        rw [← tateEvalRingHom_apply hφ h1 hx, map_sum]
        simp only [map_mul, tateEvalRingHom_apply, hfc', hfb']
      have heq : (a : E) - ∑ i, c i * b' i = ∑ i, c i * (b i - b' i) := by
        rw [hca]; simp only [mul_sub, Finset.sum_sub_distrib]
      rw [hev, heq]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (mul_nonneg hδ0 (norm_nonneg _)) fun i _ => ?_
      have hci : ‖c i‖ ≤ ‖(a : E)‖ := by
        rw [← hfc' i]; exact (norm_tateEval_le hφ h1 hx _).trans (hfc i)
      rw [norm_mul, mul_comm δ]
      exact mul_le_mul hci (hδ i) (norm_nonneg _) (norm_nonneg _)
  choose g hg1 hg2 using hstep
  let nxt : A → A := fun a => ⟨a - tateEval K'.subtype x (g a), A.sub_mem a.2 (hmem _)⟩
  intro y hy
  let z : ℕ → A := fun k => nxt^[k] ⟨y, hy⟩
  have hzs : ∀ k, ((z (k + 1) : A) : E) = z k - tateEval K'.subtype x (g (z k)) := fun k => by
    simp only [z]; rw [Function.iterate_succ_apply']
  have hz : ∀ k, ‖((z k : A) : E)‖ ≤ δ ^ k * ‖y‖ := by
    intro k
    induction k with
    | zero => simp [z]
    | succ k ih =>
      rw [hzs k]
      calc _ ≤ δ * ‖((z k : A) : E)‖ := hg2 _
        _ ≤ δ * (δ ^ k * ‖y‖) := mul_le_mul_of_nonneg_left ih hδ0
        _ = δ ^ (k + 1) * ‖y‖ := by ring
  let t : ℕ → TateAlgebra (Fin M) ↥K' := fun k => g (z k)
  have ht : ∀ k, ‖t k‖ ≤ δ ^ k * ‖y‖ := fun k => (hg1 _).trans (hz k)
  have hsum : Summable t :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hδ0 hδ1).mul_right ‖y‖) ht
  have hnorm : ‖∑' k, t k‖ ≤ ‖y‖ :=
    Desingularization.SemistableReduction.AffinoidFrames.FrobeniusSpan.norm_tsum_le_of_norm_le (norm_nonneg _) fun k =>
      (ht k).trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hδ0 hδ1.le))
  have key : tateEval K'.subtype x (∑' k, t k) = y := by
    have h2 := (hsum.hasSum.map (tateEvalRingHom hφ h1 hx) (continuous_tateEval hφ h1 hx)).tendsto_sum_nat
    have hps : ∀ n, ∑ i ∈ Finset.range n, ((tateEvalRingHom hφ h1 hx) ∘ t) i = y - ((z n : A) : E) := by
      intro n
      have : ∀ i, ((tateEvalRingHom hφ h1 hx) ∘ t) i = ((z i : A) : E) - ((z (i + 1) : A) : E) := by
        intro i; simp only [Function.comp_apply, tateEvalRingHom_apply, t, hzs i]; ring
      simp only [this]
      rw [Finset.sum_range_sub']; rfl
    simp only [hps] at h2
    have hz0 : Tendsto (fun n => ((z n : A) : E)) atTop (𝓝 0) := by
      refine squeeze_zero_norm hz ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hδ0 hδ1).mul_const ‖y‖
    have h3 : Tendsto (fun n => y - ((z n : A) : E)) atTop (𝓝 y) := by
      simpa using (tendsto_const_nhds (x := y)).sub hz0
    rw [← tateEvalRingHom_apply hφ h1 hx]
    exact tendsto_nhds_unique h2 h3
  have := memTateAlgebra_tateEval K' x (∑' k, t k) hnorm
  rwa [key] at this

end Desingularization.SemistableReduction.AffinoidFrames.FrameExtension
