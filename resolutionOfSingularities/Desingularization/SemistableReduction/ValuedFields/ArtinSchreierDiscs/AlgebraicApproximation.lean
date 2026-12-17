import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ClearingDenominators
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift

variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]
variable {σ : Type*} {N : Subfield Q} (R : N →+* MvPowerSeries σ Q)

theorem isAlgebraic_of_norm_sub_lt (hR1 : ∀ (a : N) I, ‖coeff I (R a)‖ ≤ ‖(a : Q)‖)
    (hR2 : ∀ a, constantCoeff (R a) = a) (Ks : Subfield Q) (Lr : Subring Q)
    (hrg : Subring.closure ((Ks : Set Q) ∪ Lr) ≤ N.toSubring)
    (hall : ∀ ρ : ℝ, 0 ≤ ρ → ∃ c ∈ Ks, ‖c‖ = ρ) (e : N) (he : ‖(e : Q)‖ ≤ 1) (x' : Q)
    (hx' : ‖x' - e‖ < 1) (halg : IsAlgebraic (Ks ⊔ Subfield.closure (Lr : Set Q) : Subfield Q) x') :
    IsAlgebraic (Algebra.adjoin (extensionField Q) (image R (Subring.closure ((Ks : Set Q) ∪ Lr))))
      (reduction (R e)) := by
  classical
  set rg := Subring.closure ((Ks : Set Q) ∪ Lr) with hrg_def
  obtain ⟨p, hp0, hpx⟩ := halg
  set d := p.natDegree with hd
  obtain ⟨D, hD, hD0, hDf⟩ := exists_clear_denominators rg _ (fun x hx => exists_eq_div Ks Lr x hx)
    (Finset.range (d + 1)) (fun n => ((p.coeff n : _) : Q)) (fun n _ => (p.coeff n).2)
  set f : ℕ → Q := fun n => D * ((p.coeff n : _) : Q) with hf_def
  have hf0 : ∀ n, d < n → f n = 0 := by
    intro n hn
    simp [f, Polynomial.coeff_eq_zero_of_natDegree_lt hn]
  have hf_rg : ∀ n, f n ∈ rg := by
    intro n
    by_cases hn : n ≤ d
    · exact hDf n (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
    · rw [hf0 n (not_le.1 hn)]; exact rg.zero_mem
  obtain ⟨n₀, hn₀, hmax⟩ := Finset.exists_max_image (Finset.range (d + 1)) (fun n => ‖f n‖)
    ⟨0, by simp⟩
  set M := ‖f n₀‖ with hM
  have hfd : f d ≠ 0 := by
    refine mul_ne_zero hD0 fun h => Polynomial.leadingCoeff_ne_zero.2 hp0 (Subtype.ext h)
  have hMpos : 0 < M :=
    lt_of_lt_of_le (norm_pos_iff.2 hfd) (hmax d (Finset.mem_range.2 (Nat.lt_succ_self d)))
  obtain ⟨c, hcK, hc⟩ := hall M⁻¹ (inv_nonneg.2 hMpos.le)
  have hc_rg : c ∈ rg := Subring.subset_closure (Or.inl hcK)
  set q : ℕ → Q := fun n => c * f n with hq_def
  have hq : ∀ n, q n ∈ rg ∧ ‖q n‖ ≤ 1 := by
    intro n
    refine ⟨rg.mul_mem hc_rg (hf_rg n), ?_⟩
    simp only [q, norm_mul, hc]
    by_cases hn : n ≤ d
    · calc M⁻¹ * ‖f n‖ ≤ M⁻¹ * M :=
            mul_le_mul_of_nonneg_left (hmax n (Finset.mem_range.2 (Nat.lt_succ_of_le hn)))
              (inv_nonneg.2 hMpos.le)
        _ = 1 := inv_mul_cancel₀ hMpos.ne'
    · rw [hf0 n (not_le.1 hn), norm_zero, mul_zero]; exact zero_le_one
  have hq1 : ‖q n₀‖ = 1 := by
    simp only [q, norm_mul, hc]; exact inv_mul_cancel₀ hMpos.ne'
  have hsum' : ∑ n ∈ Finset.range (d + 1), q n * x' ^ n = 0 := by
    have h := hpx
    rw [Polynomial.aeval_eq_sum_range] at h
    have e2 : ∑ n ∈ Finset.range (d + 1), q n * x' ^ n =
        c * D * ∑ n ∈ Finset.range (p.natDegree + 1), p.coeff n • x' ^ n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Subfield.smul_def, smul_eq_mul]
      simp only [q, f]
      ring
    rw [e2, h, mul_zero]
  have hx'1 : ‖x'‖ ≤ 1 := by
    have : x' = (x' - e) + e := by ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx'.le he)
  have hs : ‖∑ n ∈ Finset.range (d + 1), q n * (e : Q) ^ n‖ < 1 := by
    have e3 : ∑ n ∈ Finset.range (d + 1), q n * (e : Q) ^ n =
        ∑ n ∈ Finset.range (d + 1), q n * ((e : Q) ^ n - x' ^ n) := by
      rw [← sub_zero (∑ n ∈ Finset.range (d + 1), q n * (e : Q) ^ n), ← hsum',
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    rw [e3]
    apply norm_sum_lt_one
    intro n _
    rw [norm_mul]
    have h1 := norm_pow_sub_pow_lt he hx'1 (by rw [norm_sub_rev]; exact hx') n
    calc ‖q n‖ * ‖(e : Q) ^ n - x' ^ n‖ ≤ 1 * ‖(e : Q) ^ n - x' ^ n‖ :=
          mul_le_mul_of_nonneg_right (hq n).2 (norm_nonneg _)
      _ < 1 := by rwa [one_mul]
  exact isAlgebraic_of_relation R hR1 hR2 rg hrg d q hq n₀
    (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn₀)) hq1 e he hs

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift
