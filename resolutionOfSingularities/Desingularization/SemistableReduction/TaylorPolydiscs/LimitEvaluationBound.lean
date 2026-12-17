import Desingularization.SemistableReduction.TaylorPolydiscs.LimitRealization
open scoped Topology
open Filter MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.RootNormEstimates

variable {ι : Type u} {H : ι → Type u} [∀ a, NormedField (H a)] [∀ a, IsUltrametricDist (H a)]
  [∀ a, CompleteSpace (H a)] {U : Ultrafilter ι} (D : Ultralimit H U) {j : ℕ}

lemma exists_finset_mul_pow_degree_le {C r : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr : r < 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : Finset (Fin j →₀ ℕ), ∀ I ∉ F, C * r ^ I.degree ≤ ε := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (by linarith : (0:ℝ) < C + 1)) hr
  refine ⟨(Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_degree_le (σ := Fin j) N).toFinset, fun I hI => ?_⟩
  simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_le] at hI
  have h1 : r ^ I.degree ≤ r ^ N := pow_le_pow_of_le_one hr0 hr.le hI.le
  have h2 : (C + 1) * r ^ N < ε := by rwa [lt_div_iff₀' (by linarith)] at hN
  nlinarith [pow_nonneg hr0 I.degree, pow_nonneg hr0 N]

variable {E : Type u} [NormedField E]

lemma norm_evalAt_map_le_of_coeff_bound {K : Type u} [NormedField K] [IsUltrametricDist K] (g : E →+* K)
    (hg : ∀ x, ‖g x‖ = ‖x‖) (f : MvPowerSeries (Fin j) E) (e : Fin j → K) {B C r : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr : r ≤ 1)
    (he : ∀ m, ‖e m‖ ≤ B) (hf : ∀ I, ‖coeff I f‖ * B ^ I.degree ≤ C * r ^ I.degree) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum e (map g f)‖ ≤ C :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hC fun I => by
    rw [coeff_map, norm_mul, hg]
    calc ‖coeff I f‖ * ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval e I‖ ≤ ‖coeff I f‖ * B ^ I.degree :=
          mul_le_mul_of_nonneg_left (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree hB he I) (norm_nonneg _)
      _ ≤ C * r ^ I.degree := hf I
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr0 hr) hC
      _ = C := mul_one C

theorem Ultralimit.toLimit_mkBounded_evalAt (g : ∀ a, E →+* H a) (hg : ∀ a x, ‖g a x‖ = ‖x‖) (f : MvPowerSeries (Fin j) E)
    (e : ∀ a, Fin j → H a) {B C r : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr : r < 1)
    (he : ∀ a m, ‖e a m‖ ≤ B) (hf : ∀ I, ‖coeff I f‖ * B ^ I.degree ≤ C * r ^ I.degree)
    (hb : ∃ K : ℝ, ∀ a, ‖Desingularization.NonarchimedeanAnalysis.evalTsum (e a) (map (g a) f)‖ ≤ K) :
    D.φ (D.mkBounded (fun a => Desingularization.NonarchimedeanAnalysis.evalTsum (e a) (map (g a) f)) hb) =
      Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => D.φ (D.vecOfBounded e B he m)) (map (D.φ.comp (D.ofContractingFamily g fun a x => (hg a x).le)) f) := by
  have hterm : ∀ a I, ‖coeff I (map (g a) f) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (e a) I‖ ≤ C * r ^ I.degree := fun a I => by
    rw [coeff_map, norm_mul, hg]
    exact (mul_le_mul_of_nonneg_left (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree hB (he a) I) (norm_nonneg _)).trans (hf I)
  set t : (Fin j →₀ ℕ) → D.R := fun I => D.ofContractingFamily g (fun a x => (hg a x).le) (coeff I f) * monomialEval (D.vecOfBounded e B he) I
  have ht : ∀ I a, ((t I : D.R) : ∀ a, H a) a = coeff I (map (g a) f) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (e a) I := fun I a => by
    simp only [t, Subring.coe_mul, Pi.mul_apply, Ultralimit.coe_monomialEval_apply, Ultralimit.ofContractingFamily_apply, coeff_map]; rfl
  have hs := D.hasSum_toLimit t (D.mkBounded _ hb) (fun a => by
      simp only [ht, Ultralimit.coe_mkBounded]
      exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_of_norm_le_geometric hr0 hr (hterm a)).hasSum)
    (fun ε hε => by
      obtain ⟨F, hF⟩ := exists_finset_mul_pow_degree_le (j := j) hC hr0 hr ε hε
      exact ⟨F, fun I hI a => by rw [ht]; exact (hterm a I).trans (hF I hI)⟩)
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ← hs.tsum_eq]
  refine tsum_congr fun I => ?_
  simp only [t, map_mul, Ultralimit.toLimit_monomialEval, coeff_map, RingHom.comp_apply]

end Desingularization.SemistableReduction.UniversalPolydiscs.RootNormEstimates
