import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftIndependentOfLift.ChartDistanceOfMoveLift
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.NaturalLifts
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.NaturalLiftsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltChange.UntiltChange
section

open NNReal

universe u w'

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltChange.untiltNorm_teichmuller_mul_le_of_change_untilt (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ ξ' : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (hξ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ') (B : ℝ≥0)
    (c : O) (d : WittVector p O)
    (hc : V.v c ≠ 0) (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (WittVector.teichmuller p c * d) ≤ B * V.v c)
    (hξξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ ξ' ≤ B) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ' (WittVector.teichmuller p c * d) ≤ B * V.v c := by
  obtain ⟨hTm, hmul, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ
  obtain ⟨hTm', hmul', -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ'
  have hu := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormSymmUltrametric V ξ' ξ hξ' hξ).2 d
  rw [hmul, hTm, mul_comm B] at hx
  rw [hmul', hTm', mul_comm B]
  have hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ d ≤ B := le_of_mul_le_mul_left hx (pos_iff_ne_zero.2 hc)
  exact mul_le_mul_of_nonneg_left (hu.trans (max_le hd hξξ)) zero_le

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltChange.untiltNorm_le_of_mem_span (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (B : ℝ≥0) (s : Set (WittVector p O))
    (h : ∀ x ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x ≤ B) : ∀ x ∈ Ideal.span s, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x ≤ B := by
  obtain ⟨-, hmul, hadd, -, hzero, hle1, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [(hzero 0).2 (Ideal.zero_mem _)]; exact zero_le
  | add x y _ _ hx hy => exact (hadd x y).trans (max_le hx hy)
  | smul a x _ hx => rw [smul_eq_mul, hmul]; exact (mul_le_of_le_one_left zero_le (hle1 a)).trans hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltChange.map_sub_map_prod_pow_mem_span_coord_sub {nB : ℕ} {SB : Type w'} [CommRing SB] (CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB) (j₁ j₂ : SB →+* WittVector p O)
    (N : ℕ) :
    j₂ (∏ l, CB.coord l ^ (N * CB.α l)) - j₁ (∏ l, CB.coord l ^ (N * CB.α l)) ∈
      Ideal.span (Set.range fun l => j₂ (CB.coord l) - j₁ (CB.coord l)) := by
  have h : ∀ l, Ideal.Quotient.mk (Ideal.span (Set.range fun l => j₂ (CB.coord l) - j₁ (CB.coord l))) (j₂ (CB.coord l)) =
      Ideal.Quotient.mk (Ideal.span (Set.range fun l => j₂ (CB.coord l) - j₁ (CB.coord l))) (j₁ (CB.coord l)) :=
    fun l => Ideal.Quotient.eq.2 (Ideal.subset_span ⟨l, rfl⟩)
  rw [← Ideal.Quotient.eq]
  simp only [map_prod, map_pow, h]

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.moves_respect_equivalence {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (nB : ℕ) (SB : Type w') [CommRing SB] : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.MovesRespectEquivalence V nB SB := by
  intro hac CB N l j₁ j₂ jβ₁ jβ₂ τ₁ τ₂ β g₁ g₂ hN hj₁ hj₂ _ hg₁ hg₂ hS hm₁ hm₂ _ hD₂
  obtain ⟨hsc, hd, hgS⟩ := hS
  have hF₂ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V nB SB CB j₂ τ₂ hj₂
  have hL₁ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftIndependentOfLift.isPointLift_moveLift V CB N hN j₁ jβ₁ τ₁ β hj₁ hm₁
  have hL₂ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftIndependentOfLift.isPointLift_moveLift V CB N hN j₂ jβ₂ τ₂ β hj₂ hm₂
  set r := V.v (∏ i, τ₁ i ^ CB.α i) with hr
  set B : ℝ≥0 := r ^ (N + 1) with hB
  have hrlt : r < 1 := hj₁.2.2
  have hBr : B ≤ r := pow_le_of_le_one zero_le hrlt.le (by omega)
  have hB1 : B ≤ 1 := hBr.trans hrlt.le
  have hτ0 : ∀ i ∈ CB.xs, V.v (τ₁ i) ≠ 0 := by
    intro i hi h0
    apply hj₁.2.1
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [V.eq_zero _ h0]
    exact zero_pow (by have := CB.α_pos i hi; omega)
  set νn : Fin nB → ℝ≥0 := fun i => if i ∈ CB.xs then V.v (τ₁ i) else 1 with hνn
  have hνpos : ∀ i, 0 < νn i := by
    intro i
    simp only [hνn]
    split_ifs with hi
    · exact pos_iff_ne_zero.2 (hτ0 i hi)
    · exact one_pos
  have hνle : ∀ i, νn i ≤ 1 := by
    intro i
    simp only [hνn]
    split_ifs
    · exact V.le_one _
    · exact le_rfl
  obtain ⟨hTm₂, hmul₂, hadd₂, -, -, -, -, -, -, hunit₂, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hF₂
  obtain ⟨hTm, hmul, hadd, -, hzero, hle1, -, -, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hD₂
  have hdiff₂ : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j₂ (CB.equation p)) (j₂ (CB.coord i) - j₁ (CB.coord i)) ≤ B * νn i := by
    intro i
    have h := (Finset.le_sup (f := fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j₂ (CB.equation p)) (j₂ (CB.coord i) - j₁ (CB.coord i)) /
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j₂ (CB.equation p)) (j₁ (CB.logCoordOrOne i))) (Finset.mem_univ i)).trans hd
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftIndependentOfLift.untiltNorm_unit V CB j₁ τ₁ hj₁ _ hF₂ i] at h
    exact (div_le_iff₀ (hνpos i)).1 h
  have hτle : ∀ i ∈ CB.xs, V.v (τ₂ i) ≤ V.v (τ₁ i) := by
    intro i hi
    obtain ⟨w₁, hw₁, e₁⟩ := hj₁.1 i hi
    obtain ⟨w₂, hw₂, e₂⟩ := hj₂.1 i hi
    have e : j₂ (CB.coord i) = j₁ (CB.coord i) + (j₂ (CB.coord i) - j₁ (CB.coord i)) := by ring
    have hl : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j₂ (CB.equation p)) (j₂ (CB.coord i)) = V.v (τ₂ i) := by
      rw [e₂, hmul₂, hTm₂, hunit₂ _ hw₂, mul_one]
    have hl1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j₂ (CB.equation p)) (j₁ (CB.coord i)) = V.v (τ₁ i) := by
      rw [e₁, hmul₂, hTm₂, hunit₂ _ hw₁, mul_one]
    have h := hadd₂ (j₁ (CB.coord i)) (j₂ (CB.coord i) - j₁ (CB.coord i))
    rw [← e, hl, hl1] at h
    refine h.trans (max_le le_rfl ?_)
    have h2 := hdiff₂ i
    simp only [hνn, if_pos hi] at h2
    exact h2.trans (mul_le_of_le_one_left zero_le hB1)
  have hπ₂ : V.v (∏ i, τ₂ i ^ CB.α i) ≤ r := by
    rw [hr, map_prod, map_prod]
    refine Finset.prod_le_prod' fun i _ => ?_
    rw [map_pow, map_pow]
    by_cases hi : i ∈ CB.xs
    · exact pow_le_pow_left₀ zero_le (hτle i hi) _
    · rw [CB.α_zero i hi, pow_zero, pow_zero]
  have hdvm := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftIndependentOfLift.chartDist_moveLift_le V CB N j₂ jβ₂ τ₂ β hj₂ hm₂ hD₂
  have hdvm' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V CB j₂ jβ₂ ≤ r ^ N := hdvm.trans (pow_le_pow_left₀ zero_le hπ₂ N)
  have hdvlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V CB j₂ jβ₂ < 1 := lt_of_le_of_lt hdvm' (pow_lt_one₀ zero_le hrlt (by omega))
  have hb1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.chartEquationNormLeDist V nB SB hac CB j₂ jβ₂ τ₂ τ₂ hj₂ hL₂ hm₂.1 hdvlt
  have hFF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (jβ₂ (CB.equation p)) (j₂ (CB.equation p)) ≤ B := by
    refine hb1.trans ?_
    rw [hB, pow_succ']
    exact mul_le_mul' hπ₂ hdvm'
  have hξξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j₂ (CB.equation p)) (jβ₂ (CB.equation p)) ≤ B := by
    rw [← (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormSymmUltrametric V _ _ hF₂ hD₂).1]; exact hFF
  have hT : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (jβ₂ (CB.equation p)) (j₂ (CB.coord i) - j₁ (CB.coord i)) ≤ B * νn i := by
    intro i
    have h2 := hdiff₂ i
    by_cases hi : i ∈ CB.xs
    · simp only [hνn, if_pos hi] at h2 ⊢
      obtain ⟨w₁, hw₁, e₁⟩ := hj₁.1 i hi
      obtain ⟨w₂, hw₂, e₂⟩ := hj₂.1 i hi
      obtain ⟨e, hee⟩ := V.dvd_of_le (τ₂ i) (τ₁ i) (hτle i hi)
      have hdd : j₂ (CB.coord i) - j₁ (CB.coord i) =
          WittVector.teichmuller p (τ₁ i) * (WittVector.teichmuller p e * w₂ - w₁) := by
        rw [e₁, e₂, hee, map_mul]; ring
      rw [hdd] at h2 ⊢
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltChange.untiltNorm_teichmuller_mul_le_of_change_untilt V _ _ hF₂ hD₂ B (τ₁ i) _ (hτ0 i hi) h2 hξξ
    · simp only [hνn, if_neg hi] at h2 ⊢
      rw [mul_one] at h2 ⊢
      exact ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormSymmUltrametric V _ _ hD₂ hF₂).2 _).trans (max_le h2 hξξ)
  have hTle : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (jβ₂ (CB.equation p)) (j₂ (CB.coord i) - j₁ (CB.coord i)) ≤ B := fun i =>
    (hT i).trans (mul_le_of_le_one_right zero_le (hνle i))
  have hXd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (jβ₂ (CB.equation p))
      (j₂ (∏ l, CB.coord l ^ (N * CB.α l)) - j₁ (∏ l, CB.coord l ^ (N * CB.α l))) ≤ B :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltChange.untiltNorm_le_of_mem_span V _ hD₂ B _ (by rintro _ ⟨l, rfl⟩; exact hTle l) _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltChange.map_sub_map_prod_pow_mem_span_coord_sub CB j₁ j₂ N)
  have hνd : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (jβ₂ (CB.equation p)) (j₂ (CB.logCoordOrOne i) - j₁ (CB.logCoordOrOne i)) ≤ B * νn i := by
    intro i
    by_cases hi : i ∈ CB.xs
    · have e : CB.logCoordOrOne i = CB.coord i := by unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne; rw [if_pos hi]
      rw [e]; exact hT i
    · have e : CB.logCoordOrOne i = 1 := by unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne; rw [if_neg hi]
      rw [e, map_one, map_one, sub_self, (hzero 0).2 (Ideal.zero_mem _)]; exact zero_le
  have hjν : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (jβ₂ (CB.equation p)) (j₁ (CB.logCoordOrOne i)) = νn i := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftIndependentOfLift.untiltNorm_unit V CB j₁ τ₁ hj₁ _ hD₂
  have hden : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (jβ₂ (CB.equation p)) (jβ₁ (CB.logCoordOrOne i)) = νn i := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftIndependentOfLift.untiltNorm_unit V CB jβ₁ τ₁ hL₁ _ hD₂
  have hnum : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (jβ₂ (CB.equation p)) (jβ₂ (CB.coord i) - jβ₁ (CB.coord i)) ≤ B * νn i := by
    intro i
    have hid : jβ₂ (CB.coord i) - jβ₁ (CB.coord i) =
        (j₂ (CB.coord i) - j₁ (CB.coord i)) +
        (j₂ (CB.logCoordOrOne i) - j₁ (CB.logCoordOrOne i)) * j₂ (∏ l, CB.coord l ^ (N * CB.α l)) * WittVector.teichmuller p (β i) +
        j₁ (CB.logCoordOrOne i) * (j₂ (∏ l, CB.coord l ^ (N * CB.α l)) - j₁ (∏ l, CB.coord l ^ (N * CB.α l))) *
          WittVector.teichmuller p (β i) := by
      rw [hm₂.2 i, hm₁.2 i]; ring
    have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (jβ₂ (CB.equation p)) ((j₂ (CB.logCoordOrOne i) - j₁ (CB.logCoordOrOne i)) * j₂ (∏ l, CB.coord l ^ (N * CB.α l)) *
        WittVector.teichmuller p (β i)) ≤ B * νn i := by
      rw [hmul, hmul]
      exact (mul_le_of_le_one_right zero_le (hle1 _)).trans
        ((mul_le_of_le_one_right zero_le (hle1 _)).trans (hνd i))
    have h3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (jβ₂ (CB.equation p)) (j₁ (CB.logCoordOrOne i) *
        (j₂ (∏ l, CB.coord l ^ (N * CB.α l)) - j₁ (∏ l, CB.coord l ^ (N * CB.α l))) *
        WittVector.teichmuller p (β i)) ≤ B * νn i := by
      rw [hmul, hmul, hjν i]
      refine (mul_le_of_le_one_right zero_le (hle1 _)).trans ?_
      rw [mul_comm B]
      exact mul_le_mul_of_nonneg_left hXd zero_le
    rw [hid]
    exact (hadd _ _).trans (max_le ((hadd _ _).trans (max_le (hT i) h2)) h3)
  have hsc' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V jβ₁ jβ₂ := by
    intro s
    have h1 := hm₂.1 s
    have h2 := hm₁.1 s
    have h3 := hsc s
    have e : jβ₂ s - jβ₁ s = (jβ₂ s - j₂ s) + (j₂ s - j₁ s) + -(jβ₁ s - j₁ s) := by ring
    rw [e, map_add WittVector.constantCoeff, map_add WittVector.constantCoeff,
      map_neg WittVector.constantCoeff]
    exact V.v.map_add_lt (V.v.map_add_lt h1 h3) (by rw [Valuation.map_neg]; exact h2)
  refine ⟨hsc', ?_, fun a => ?_⟩
  · unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist
    refine Finset.sup_le fun i _ => ?_
    rw [hden i]
    exact (div_le_iff₀ (hνpos i)).2 (hnum i)
  · obtain ⟨c₁, w₁, hw₁, e₁⟩ := hg₁ a
    obtain ⟨c₂, w₂, hw₂, e₂⟩ := hg₂ a
    have h := hgS a
    have hg1n : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j₂ (CB.equation p)) (g₁ a) = V.v c₁ := by
      rw [e₁, hmul₂, hTm₂, hunit₂ _ hw₁, mul_one]
    have hc : V.v c₂ ≤ V.v c₁ := by
      have e : g₂ a = g₁ a + (g₂ a - g₁ a) := by ring
      have h' := hadd₂ (g₁ a) (g₂ a - g₁ a)
      have hg2n : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j₂ (CB.equation p)) (g₂ a) = V.v c₂ := by
        rw [e₂, hmul₂, hTm₂, hunit₂ _ hw₂, mul_one]
      rw [← e, hg1n, hg2n] at h'
      rw [hg1n] at h
      exact h'.trans (max_le le_rfl (h.trans (mul_le_of_le_one_left zero_le hrlt.le)))
    obtain ⟨e, hee⟩ := V.dvd_of_le c₂ c₁ hc
    have hdg : g₂ a - g₁ a = WittVector.teichmuller p c₁ * (WittVector.teichmuller p e * w₂ - w₁) := by
      rw [e₁, e₂, hee, map_mul]; ring
    by_cases h0 : V.v c₁ = 0
    · rw [hdg, V.eq_zero _ h0, WittVector.teichmuller_zero, zero_mul, (hzero 0).2 (Ideal.zero_mem _)]
      exact zero_le
    · rw [hdg, e₁, hmul (WittVector.teichmuller p c₁) w₁, hTm, hunit _ hw₁, mul_one]
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltChange.untiltNorm_teichmuller_mul_le_of_change_untilt V _ _ hF₂ hD₂ r c₁ _ h0 ?_ (hξξ.trans hBr)
      rw [← hdg, ← hg1n]; exact h

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltChange.UntiltChange
