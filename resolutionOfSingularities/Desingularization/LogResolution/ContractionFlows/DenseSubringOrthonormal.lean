import Desingularization.LogResolution.ContractionFlows.OrthonormalPBasisMap
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField
open Desingularization.NonarchimedeanAnalysis (HasBoundedCoeffs supNorm IsOrthonormalPBasis)

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {p : ℕ} [hp : Fact p.Prime]
  {σ : Type} [Fintype σ] [DecidableEq σ]

def evalMonomialField (w : σ → Q) (I : σ → Fin p) : Q := ∏ m, w m ^ (I m : ℕ)

lemma exists_ne_zero_mul_mem_of_eq_div (R : Subring Q) {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → Q)
    (h : ∀ i, ∃ r ∈ R, ∃ s ∈ R, a i = r / s) : ∃ t ∈ R, t ≠ 0 ∧ ∀ i, a i * t ∈ R := by
  classical
  choose r hr s hs has using h
  let s' : ι → Q := fun i => if s i = 0 then 1 else s i
  have hs'R : ∀ i, s' i ∈ R := fun i => by
    simp only [s']; split_ifs
    · exact R.one_mem
    · exact hs i
  have hs'0 : ∀ i, s' i ≠ 0 := fun i => by
    simp only [s']; split_ifs with h
    · exact one_ne_zero
    · exact h
  refine ⟨∏ i, s' i, Subring.prod_mem _ fun i _ => hs'R i, Finset.prod_ne_zero_iff.2 fun i _ => hs'0 i,
    fun i => ?_⟩
  by_cases h0 : s i = 0
  · rw [has i, h0, div_zero, zero_mul]; exact R.zero_mem
  · rw [← Finset.mul_prod_erase Finset.univ s' (Finset.mem_univ i), has i]
    have : s' i = s i := by simp [s', h0]
    rw [this, show r i / s i * (s i * ∏ x ∈ Finset.univ.erase i, s' x) = r i * ∏ x ∈ Finset.univ.erase i, s' x by
      field_simp]
    exact R.mul_mem (hr i) (Subring.prod_mem _ fun j _ => hs'R j)

variable [CharP Q p]

theorem isOrthonormalPBasis_of_dense_subring (R : Subring Q) (F : Subfield Q) [CompleteSpace Q] (hFc : IsClosed (F : Set Q))
    (hRF : ∀ r ∈ R, r ∈ F) (hFd : ∀ x ∈ F, ∀ ε : ℝ, 0 < ε → ∃ r ∈ R, ∃ s ∈ R, ‖x - r / s‖ < ε)
    (w : σ → F) (hw1 : ∀ m, ‖w m‖ ≤ 1)
    (hspan : ∀ r ∈ R, ∃ c : (σ → Fin p) → Q, (∀ I, c I ∈ R) ∧
      r = ∑ I, evalMonomialField (fun m => (w m : Q)) I * c I ^ p)
    (horth : ∀ c : (σ → Fin p) → Q, (∀ I, c I ∈ R) → ∀ J,
      ‖c J‖ ^ p ≤ ‖∑ I, evalMonomialField (fun m => (w m : Q)) I * c I ^ p‖) : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p w := by
  set W : σ → Q := fun m => (w m : Q) with hW
  let D : Set Q := {x | ∃ r ∈ R, ∃ s ∈ R, x = r / s}
  have hDF : ∀ x ∈ D, x ∈ F := by
    rintro x ⟨r, hr, s, hs, rfl⟩; exact F.div_mem (hRF r hr) (hRF s hs)
  have hp0 : 0 < p := hp.out.pos
  have fspan : ∀ x ∈ D, ∃ a : (σ → Fin p) → Q, (∀ I, a I ∈ D) ∧ x = ∑ I, evalMonomialField W I * a I ^ p := by
    rintro x ⟨r, hr, s, hs, rfl⟩
    obtain ⟨c, hcR, hc⟩ := hspan (r * s ^ (p - 1)) (R.mul_mem hr (R.pow_mem hs _))
    by_cases hs0 : s = 0
    · refine ⟨fun _ => 0, fun _ => ⟨0, R.zero_mem, 1, R.one_mem, by simp⟩, ?_⟩
      simp [hs0, zero_pow hp0.ne']
    refine ⟨fun I => c I / s, fun I => ⟨c I, hcR I, s, hs, rfl⟩, ?_⟩
    have e1 : r / s = r * s ^ (p - 1) / s ^ p := by
      have : s ^ p = s ^ (p - 1) * s := by rw [← pow_succ, Nat.sub_add_cancel hp0]
      rw [this]; field_simp
    rw [e1, hc, Finset.sum_div]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [div_pow, mul_div_assoc]
  have forth : ∀ a : (σ → Fin p) → Q, (∀ I, a I ∈ D) → ∀ J, ‖a J‖ ^ p ≤ ‖∑ I, evalMonomialField W I * a I ^ p‖ := by
    intro a ha J
    obtain ⟨t, htR, ht0, hat⟩ := exists_ne_zero_mul_mem_of_eq_div R a (fun I => by
      obtain ⟨r, hr, s, hs, e⟩ := ha I; exact ⟨r, hr, s, hs, e⟩)
    have h1 := horth (fun I => a I * t) hat J
    have e2 : ∑ I, evalMonomialField W I * (a I * t) ^ p = t ^ p * ∑ I, evalMonomialField W I * a I ^ p := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun I _ => ?_; rw [mul_pow]; ring
    rw [e2] at h1
    simp only [norm_mul, norm_pow, mul_pow] at h1
    rw [mul_comm (‖t‖ ^ p)] at h1
    exact le_of_mul_le_mul_right h1 (pow_pos (norm_pos_iff.2 ht0) p)
  have hFD : ∀ x ∈ F, x ∈ closure D := fun x hx => Metric.mem_closure_iff.2 fun ε hε => by
    obtain ⟨r, hr, s, hs, h⟩ := hFd x hx ε hε
    exact ⟨r / s, ⟨r, hr, s, hs, rfl⟩, by rw [dist_eq_norm]; exact h⟩
  have corth : ∀ a : (σ → Fin p) → Q, (∀ I, a I ∈ F) → ∀ J, ‖a J‖ ^ p ≤ ‖∑ I, evalMonomialField W I * a I ^ p‖ := by
    intro a ha J
    let G : ((σ → Fin p) → Q) → ℝ := fun b => ‖∑ I, evalMonomialField W I * b I ^ p‖ - ‖b J‖ ^ p
    have hG : Continuous G := by fun_prop
    have hcl : IsClosed {b | 0 ≤ G b} := isClosed_le continuous_const hG
    have hsub : Set.pi Set.univ (fun _ => D) ⊆ {b | 0 ≤ G b} := fun b hb => by
      simp only [Set.mem_setOf_eq, G, sub_nonneg]
      exact forth b (fun I => hb I (Set.mem_univ _)) J
    have hmem : a ∈ closure (Set.pi Set.univ (fun _ => D)) := by
      rw [closure_pi_set]; exact fun I _ => hFD _ (ha I)
    have := hcl.closure_subset_iff.2 hsub hmem
    simpa [G, sub_nonneg] using this
  have cspan : ∀ x ∈ F, ∃ a : (σ → Fin p) → Q, (∀ I, a I ∈ F) ∧ x = ∑ I, evalMonomialField W I * a I ^ p := by
    intro x hx
    obtain ⟨d, hdD, hdx⟩ := mem_closure_iff_seq_limit.1 (hFD x hx)
    choose a haD had using fun k => fspan (d k) (hdD k)
    have hcd : CauchySeq d := hdx.cauchySeq
    have hca : ∀ I, CauchySeq fun k => a k I := by
      intro I
      rw [Metric.cauchySeq_iff] at hcd ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hcd (ε ^ p) (pow_pos hε p)
      refine ⟨N, fun m hm n hn => ?_⟩
      have h1 := corth (fun K => a m K - a n K) (fun K => F.sub_mem (hDF _ (haD m K)) (hDF _ (haD n K))) I
      have e3 : ∑ K, evalMonomialField W K * (a m K - a n K) ^ p = d m - d n := by
        rw [had m, had n, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun K _ => ?_
        rw [sub_pow_char, mul_sub]
      rw [e3, ← dist_eq_norm, ← dist_eq_norm] at h1
      exact lt_of_pow_lt_pow_left₀ p hε.le (h1.trans_lt (hN m hm n hn))
    choose b hb using fun I => cauchySeq_tendsto_of_complete (hca I)
    refine ⟨b, fun I => hFc.mem_of_tendsto (hb I) (Filter.Eventually.of_forall fun k => hDF _ (haD k I)), ?_⟩
    have ht : Filter.Tendsto (fun k => ∑ I, evalMonomialField W I * a k I ^ p) Filter.atTop
        (nhds (∑ I, evalMonomialField W I * b I ^ p)) :=
      tendsto_finsetSum _ fun I _ => ((hb I).pow p).const_mul _
    have ht' : Filter.Tendsto d Filter.atTop (nhds (∑ I, evalMonomialField W I * b I ^ p)) := by
      refine ht.congr fun k => ?_; rw [had k]
    exact tendsto_nhds_unique hdx ht'
  refine ⟨fun x => ?_, fun a J => ⟨?_, hw1⟩⟩
  · obtain ⟨a, haF, ha⟩ := cspan x x.2
    refine ⟨fun I => ⟨a I, haF I⟩, Subtype.ext ?_⟩
    rw [ha]; simp [evalMonomialField, W]
  · have := corth (fun I => (a I : Q)) (fun I => (a I).2) J
    have e4 : ((∑ I, (∏ m, w m ^ (I m : ℕ)) * a I ^ p : F) : Q) = ∑ I, evalMonomialField W I * (a I : Q) ^ p := by
      simp [evalMonomialField, W]
    show ‖(a J : Q)‖ ^ p ≤ ‖((∑ I, (∏ m, w m ^ (I m : ℕ)) * a I ^ p : F) : Q)‖
    rw [e4]; exact this
end

end Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField
