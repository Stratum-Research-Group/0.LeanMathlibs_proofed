import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.SecondExtensionAtScaledPoint
open IntermediateField MvPolynomial Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SurfaceSubstitution
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_coeff_mul_le_norm_eval_of_isGaussTuple {L : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω} {r : Fin m → ℝ≥0}
    (hG : IsGaussTuple (normValuation Ω) L.val b r) (hr : ∀ i, 0 < r i) (q : MvPolynomial (Fin m) Ω)
    (hq : ∀ d, q.coeff d ∈ closure (L : Set Ω)) (d : Fin m →₀ ℕ) :
    ‖q.coeff d‖ * ‖∏ i, b i ^ d i‖ ≤ ‖eval b q‖ := by
  classical
  have hbn := (norm_le_norm_eval₂_of_isGaussTuple hG).1
  have hpos : ∀ e : Fin m →₀ ℕ, 0 < ‖∏ i, b i ^ e i‖ := fun e => by
    rw [norm_prod]
    exact Finset.prod_pos fun i _ => by rw [norm_pow, hbn]; exact pow_pos (by exact_mod_cast hr i) _
  by_cases h0 : q.coeff d = 0
  · rw [h0, norm_zero, zero_mul]; exact norm_nonneg _
  have hd : d ∈ q.support := mem_support_iff.2 h0
  set M := ‖q.coeff d‖ * ‖∏ i, b i ^ d i‖ with hMdef
  have hM : 0 < M := mul_pos (norm_pos_iff.2 h0) (hpos d)
  have hc : ∀ e, ∃ c ∈ L, ‖q.coeff e - c‖ * ‖∏ i, b i ^ e i‖ < M := fun e => by
    obtain ⟨c, hcL, hlt⟩ := Metric.mem_closure_iff.1 (hq e) (M / ‖∏ i, b i ^ e i‖) (div_pos hM (hpos e))
    refine ⟨c, hcL, ?_⟩
    rw [dist_eq_norm] at hlt
    rwa [lt_div_iff₀ (hpos e)] at hlt
  choose c hcL hclt using hc
  let q' : MvPolynomial (Fin m) L := ∑ e ∈ q.support, monomial e (⟨c e, hcL e⟩ : L)
  have hq'd : ((q'.coeff d : L) : Ω) = c d := by
    simp only [q', coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq' q.support d, if_pos hd]
  have hev' : eval₂ (L.val : L →+* Ω) b q' = ∑ e ∈ q.support, c e * ∏ i, b i ^ e i := by
    simp only [q', eval₂_sum, eval₂_monomial, Finsupp.prod_pow]
    rfl
  have hev : eval b q = eval₂ (L.val : L →+* Ω) b q' + ∑ e ∈ q.support, (q.coeff e - c e) * ∏ i, b i ^ e i := by
    rw [hev', ← Finset.sum_add_distrib, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  have hsmall : ‖∑ e ∈ q.support, (q.coeff e - c e) * ∏ i, b i ^ e i‖ < M := by
    obtain ⟨i, hi, hle⟩ :=
      IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty ⟨d, hd⟩ (fun e => (q.coeff e - c e) * ∏ i, b i ^ e i)
    exact hle.trans_lt (by rw [norm_mul]; exact hclt i)
  have hcd : ‖c d‖ = ‖q.coeff d‖ := by
    have h1 : ‖q.coeff d - c d‖ < ‖q.coeff d‖ := by
      have := hclt d
      rw [hMdef] at this
      exact lt_of_mul_lt_mul_right this (norm_nonneg _)
    exact Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.norm_eq_of_norm_sub_lt (by rwa [norm_sub_rev])
  have hG' := (norm_le_norm_eval₂_of_isGaussTuple hG).2 q' d
  have hbig : M ≤ ‖eval₂ (L.val : L →+* Ω) b q'‖ := by
    rw [hMdef, ← hcd, ← hq'd]; exact hG'
  rw [hev, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by linarith)]
  exact le_max_of_le_left hbig

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SurfaceSubstitution
