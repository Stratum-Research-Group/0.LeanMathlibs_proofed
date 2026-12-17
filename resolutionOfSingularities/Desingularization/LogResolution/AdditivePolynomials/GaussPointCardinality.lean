import Desingularization.LogResolution.AdditivePolynomials.GoodPointEstimates
open scoped Topology
open Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GaussPointExtension
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable (k : Type u) [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]

def IsGaussPointOver (S : Set P) (z : P) : Prop :=
  ‖z‖ = 1 ∧ ∀ G : Polynomial P, (∀ i, G.coeff i ∈ IntermediateField.adjoin k S) →
    ∀ i, ‖G.coeff i‖ ≤ ‖G.eval z‖

variable {k}

lemma exists_isGaussPointOver_of_hasGaussPoints {N : Set P} (hN : HasGaussPoints k N) {S : Set P}
    (hS : Cardinal.mk S ≤ Cardinal.mk N + Cardinal.aleph0) : ∃ z, IsGaussPointOver k S z :=
  (hN S hS).2

lemma card_union_le_card_add_alephZero {N S : Set P} (hS : Cardinal.mk S ≤ Cardinal.mk N + Cardinal.aleph0) :
    Cardinal.mk (N ∪ S : Set P) ≤ Cardinal.mk N + Cardinal.aleph0 := by
  refine (Cardinal.mk_union_le _ _).trans ?_
  rcases lt_or_ge (Cardinal.mk N) Cardinal.aleph0 with h | h
  · calc Cardinal.mk N + Cardinal.mk S ≤ Cardinal.aleph0 + (Cardinal.mk N + Cardinal.aleph0) :=
          add_le_add h.le hS
      _ = Cardinal.mk N + Cardinal.aleph0 := by
          rw [← add_assoc, add_comm Cardinal.aleph0, add_assoc, Cardinal.aleph0_add_aleph0]
  · calc Cardinal.mk N + Cardinal.mk S ≤ Cardinal.mk N + (Cardinal.mk N + Cardinal.aleph0) :=
          add_le_add le_rfl hS
      _ = Cardinal.mk N + Cardinal.aleph0 := by
          rw [← add_assoc, Cardinal.add_eq_self h]

lemma card_le_card_add_alephZero (N : Set P) : Cardinal.mk N ≤ Cardinal.mk N + Cardinal.aleph0 :=
  le_self_add

lemma card_image_le_card_add_alephZero (N : Set P) (f : P → P) :
    Cardinal.mk (f '' N) ≤ Cardinal.mk N + Cardinal.aleph0 :=
  Cardinal.mk_image_le.trans le_self_add

lemma card_singleton_le_card_add_alephZero (N : Set P) (t : P) :
    Cardinal.mk ({t} : Set P) ≤ Cardinal.mk N + Cardinal.aleph0 := by
  rw [Cardinal.mk_singleton]
  exact (Cardinal.one_le_aleph0).trans le_add_self

variable [CompleteSpace P]

lemma norm_coeff_le_norm_evalSeries {S : Set P} {z : P} (hz : IsGaussPointOver k S z) {f : PowerSeries P} (hf : CoeffTendstoZero f)
    (hS : ∀ m, PowerSeries.coeff m f ∈ IntermediateField.adjoin k S) (i : ℕ) :
    ‖PowerSeries.coeff i f‖ ≤ ‖evalSeries f z‖ := by
  classical
  set A := ‖PowerSeries.coeff i f‖ with hA
  rcases (norm_nonneg (PowerSeries.coeff i f)).eq_or_lt with h0 | hpos
  · rw [hA, ← h0]; exact norm_nonneg _
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.1 hf) (A / 2) (by linarith)
  set M := max M₀ (i + 1)
  let G : Polynomial P := ∑ m ∈ Finset.range M, Polynomial.monomial m (PowerSeries.coeff m f)
  have hGc : ∀ j, G.coeff j = if j < M then PowerSeries.coeff j f else 0 := by
    intro j
    simp only [G, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
    split_ifs with hj
    · rw [Finset.sum_eq_single j (fun b _ hb => if_neg hb) (fun h => absurd (Finset.mem_range.2 hj) h),
        if_pos rfl]
    · refine Finset.sum_eq_zero fun b hb => if_neg fun e => hj ?_
      rw [← e]; exact Finset.mem_range.1 hb
  have hGe : G.eval z = ∑ m ∈ Finset.range M, PowerSeries.coeff m f * z ^ m := by
    simp [G, Polynomial.eval_finsetSum]
  have hzn : ‖z‖ ≤ 1 := hz.1.le
  have hGi : A ≤ ‖G.eval z‖ := by
    have := hz.2 G (fun j => by rw [hGc]; split_ifs; exacts [hS j, zero_mem _]) i
    rwa [hGc, if_pos (by omega)] at this
  have hs := summable_coeff_mul_pow hf hzn
  have hsplit : evalSeries f z = G.eval z + ∑' j, PowerSeries.coeff (j + M) f * z ^ (j + M) := by
    rw [hGe, evalSeries, ← hs.sum_add_tsum_nat_add M]
  have htail : ‖∑' j, PowerSeries.coeff (j + M) f * z ^ (j + M)‖ ≤ A / 2 := by
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (by linarith) fun j => (norm_coeff_mul_pow_le hzn _).trans ?_
    have := hM₀ (j + M) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
    exact this.le
  by_contra hlt
  push Not at hlt
  have : G.eval z = evalSeries f z - ∑' j, PowerSeries.coeff (j + M) f * z ^ (j + M) := by
    rw [hsplit]; ring
  have h2 : ‖G.eval z‖ < A := by
    rw [this]; exact norm_sub_lt_of_lt hlt (by linarith)
  linarith

end
end Desingularization.LogResolution.AnalyticFrames.GaussPointExtension
