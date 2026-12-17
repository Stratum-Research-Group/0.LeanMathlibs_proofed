import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.NormalizedBlowupChartQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.EtaleChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.ChartDistanceUltrametric
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.NearnessViaTeichmullerSpan
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SchwarzLemmaConstNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

universe u v' w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace OpenBallLeadingTerms

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceUltrametric

variable (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V)
include hN

theorem v_eq_one_of_isUnit {u : O} (hu : IsUnit u) : V.v u = 1 := by
  obtain ⟨u', hu'⟩ := hu.exists_right_inv
  apply le_antisymm (V.le_one u)
  have h1 : V.v u * V.v u' = 1 := by rw [← map_mul, hu', map_one]
  calc (1 : ℝ≥0) = V.v u * V.v u' := h1.symm
    _ ≤ V.v u * 1 := mul_le_mul_of_nonneg_left (V.le_one u') (by positivity)
    _ = V.v u := mul_one _

theorem untiltNorm_le_untiltNorm_natCast_of_mem_span {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {x : WittVector p O}
    (hx : x ∈ Ideal.span {(p : WittVector p O)}) :
    untiltNorm V ξ x ≤ untiltNorm V ξ (p : WittVector p O) := by
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  rw [(hN ξ hξ).2.1]
  calc untiltNorm V ξ y * untiltNorm V ξ (p : WittVector p O) ≤ 1 * untiltNorm V ξ (p : WittVector p O) :=
        mul_le_mul_of_nonneg_right ((hN ξ hξ).2.2.2.2.2.1 y) (by positivity)
    _ = _ := one_mul _

theorem untiltNorm_le_max_coeff_zero {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x : WittVector p O) :
    untiltNorm V ξ x ≤ max (V.v (x.coeff 0)) (untiltNorm V ξ (p : WittVector p O)) := by
  have h := (hN ξ hξ).2.2.1 (WittVector.teichmuller p (x.coeff 0))
    (x - WittVector.teichmuller p (x.coeff 0))
  rw [add_sub_cancel, (hN ξ hξ).1] at h
  exact h.trans (max_le_max le_rfl (untiltNorm_le_untiltNorm_natCast_of_mem_span V hN hξ (SchwarzConstantTerm.sub_teichmuller_coeff_zero_mem_span x)))

theorem untiltNorm_lt_one_of_v_coeff_zero_lt_one {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x : WittVector p O)
    (h : V.v (x.coeff 0) < 1) :
    untiltNorm V ξ x < 1 :=
  (untiltNorm_le_max_coeff_zero V hN hξ x).trans_lt (max_lt h (hN ξ hξ).2.2.2.2.2.2.2.2.2.2)

theorem v_coeff_zero_lt_one_of_untiltNorm_lt_one {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (z : WittVector p O)
    (h : untiltNorm V ξ z < 1) :
    V.v (z.coeff 0) < 1 := by
  by_contra hc
  have h1 : V.v (z.coeff 0) = 1 := le_antisymm (V.le_one _) (not_lt.1 hc)
  have h2 := untiltNorm_sub_le_max V hN hξ z (z - WittVector.teichmuller p (z.coeff 0))
  rw [sub_sub_cancel, (hN ξ hξ).1, h1] at h2
  have h3 := (untiltNorm_le_untiltNorm_natCast_of_mem_span V hN hξ (SchwarzConstantTerm.sub_teichmuller_coeff_zero_mem_span z)).trans_lt
    (hN ξ hξ).2.2.2.2.2.2.2.2.2.2
  exact absurd (h2.trans_lt (max_lt h h3)) (lt_irrefl 1)

theorem untiltNorm_teichmuller_mul_unit {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (c : O) {w : WittVector p O}
    (hw : IsUnit w) :
    untiltNorm V ξ (WittVector.teichmuller p c * w) = V.v c := by
  rw [(hN ξ hξ).2.1, (hN ξ hξ).1, (hN ξ hξ).2.2.2.2.2.2.2.2.2.1 w hw, mul_one]

theorem sameLeadingTerm_of_untiltNorm_sub_lt {ξ ξ' : WittVector p O} (hξ : IsDistinguished V ξ) (hξ' : IsDistinguished V ξ') {τ : O}
    (hτ : τ ≠ 0) {w : WittVector p O}
    (hw : IsUnit w) {x' : WittVector p O}
    (h : untiltNorm V ξ' (x' - WittVector.teichmuller p τ * w) < V.v τ) :
    SameLeadingTerm V ξ ξ' (WittVector.teichmuller p τ * w) x' := by
  have hτv : 0 < V.v τ := pos_iff_ne_zero.2 (fun h0 => hτ (V.eq_zero _ h0))
  have hw0 : V.v (w.coeff 0) = 1 :=
    v_eq_one_of_isUnit V hN (by rw [← WittVector.constantCoeff_apply]; exact hw.map _)
  have hvb : V.v (τ * w.coeff 0) = V.v τ := by rw [map_mul, hw0, mul_one]
  have hd : WittVector.teichmuller p τ * w - WittVector.teichmuller p (τ * w.coeff 0) =
      WittVector.teichmuller p τ * (w - WittVector.teichmuller p (w.coeff 0)) := by
    rw [map_mul, mul_sub]
  have small : ∀ ζ, IsDistinguished V ζ → untiltNorm V ζ
      (WittVector.teichmuller p τ * w - WittVector.teichmuller p (τ * w.coeff 0)) < V.v τ := by
    intro ζ hζ
    rw [hd, (hN ζ hζ).2.1, (hN ζ hζ).1]
    have := (untiltNorm_le_untiltNorm_natCast_of_mem_span V hN hζ (SchwarzConstantTerm.sub_teichmuller_coeff_zero_mem_span w)).trans_lt
      (hN ζ hζ).2.2.2.2.2.2.2.2.2.2
    calc V.v τ * untiltNorm V ζ (w - WittVector.teichmuller p (w.coeff 0)) < V.v τ * 1 :=
          mul_lt_mul_of_pos_left this hτv
      _ = _ := mul_one _
  refine ⟨τ * w.coeff 0, ?_, ?_, ?_⟩
  · intro hb
    rw [hb, map_zero] at hvb
    exact hτv.ne hvb
  · rw [hvb]; exact small ξ hξ
  · rw [hvb]
    calc untiltNorm V ξ' (x' - WittVector.teichmuller p (τ * w.coeff 0))
        = untiltNorm V ξ' ((x' - WittVector.teichmuller p τ * w) +
            (WittVector.teichmuller p τ * w - WittVector.teichmuller p (τ * w.coeff 0))) := by
          rw [sub_add_sub_cancel]
      _ ≤ max _ _ := (hN ξ' hξ').2.2.1 _ _
      _ < V.v τ := max_lt h (small ξ' hξ')

theorem untiltNorm_sub_lt_of_sameLeadingTerm {ξ ξ' : WittVector p O} (hξ : IsDistinguished V ξ) (hξ' : IsDistinguished V ξ') (τ : O)
    {w : WittVector p O}
    (hw : IsUnit w) {x' : WittVector p O}
    (h : SameLeadingTerm V ξ ξ' (WittVector.teichmuller p τ * w) x') :
    untiltNorm V ξ' (x' - WittVector.teichmuller p τ * w) < V.v τ := by
  obtain ⟨b, hb0, h1, h2⟩ := h
  have hvb0 : V.v b ≠ 0 := fun h0 => hb0 (V.eq_zero _ h0)
  have hbpos : 0 < V.v b := pos_iff_ne_zero.2 hvb0
  have hvτ : V.v τ = V.v b := by
    rw [← untiltNorm_teichmuller_mul_unit V hN hξ τ hw, ← (hN ξ hξ).1 b]
    apply untiltNorm_eq_of_untiltNorm_sub_lt V hN hξ
    rwa [(hN ξ hξ).1]
  obtain ⟨c, hc⟩ := V.dvd_of_le τ b hvτ.le
  have hz : WittVector.teichmuller p τ * w - WittVector.teichmuller p b =
      WittVector.teichmuller p b * (WittVector.teichmuller p c * w - 1) := by
    rw [hc, map_mul]; ring
  have hzξ : untiltNorm V ξ (WittVector.teichmuller p c * w - 1) < 1 := by
    have h1' := h1
    rw [hz, (hN ξ hξ).2.1, (hN ξ hξ).1] at h1'
    exact lt_of_mul_lt_mul_left (by rwa [mul_one]) (by positivity)
  have hzξ' : untiltNorm V ξ' (WittVector.teichmuller p c * w - 1) < 1 :=
    untiltNorm_lt_one_of_v_coeff_zero_lt_one V hN hξ' _ (v_coeff_zero_lt_one_of_untiltNorm_lt_one V hN hξ _ hzξ)
  have h3 : untiltNorm V ξ' (WittVector.teichmuller p τ * w - WittVector.teichmuller p b) < V.v b := by
    rw [hz, (hN ξ' hξ').2.1, (hN ξ' hξ').1]
    calc V.v b * untiltNorm V ξ' (WittVector.teichmuller p c * w - 1) < V.v b * 1 :=
          mul_lt_mul_of_pos_left hzξ' hbpos
      _ = V.v b := mul_one _
  rw [hvτ]
  calc untiltNorm V ξ' (x' - WittVector.teichmuller p τ * w)
      = untiltNorm V ξ' ((x' - WittVector.teichmuller p b) -
          (WittVector.teichmuller p τ * w - WittVector.teichmuller p b)) := by
        rw [sub_sub_sub_cancel_right]
    _ ≤ max _ _ := untiltNorm_sub_le_max V hN hξ' _ _
    _ < V.v b := max_lt h2 h3

theorem sup_untiltNorm_div_lt_one_iff_sameLeadingTerm {n : ℕ} {ξ ξ' : WittVector p O} (hξ : IsDistinguished V ξ) (hξ' : IsDistinguished V ξ')
    (xs : Finset (Fin n))
    (x x' : Fin n → WittVector p O) (den : Fin n → ℝ≥0) (τ₀ : Fin n → O)
    (hx : ∀ i ∈ xs, ∃ w : WittVector p O, IsUnit w ∧ x i = WittVector.teichmuller p (τ₀ i) * w)
    (hτ : ∀ i ∈ xs, τ₀ i ≠ 0)
    (hin : ∀ i ∈ xs, den i = V.v (τ₀ i)) (hout : ∀ i ∉ xs, den i = 1)
    (hcen : ∀ i, V.v ((x' i - x i).coeff 0) < 1) :
    (Finset.univ.sup (fun i => untiltNorm V ξ' (x' i - x i) / den i) < 1 ↔
      ∀ i ∈ xs, SameLeadingTerm V ξ ξ' (x i) (x' i)) := by
  have hpos : ∀ i, 0 < den i := by
    intro i
    by_cases hi : i ∈ xs
    · rw [hin i hi]; exact pos_iff_ne_zero.2 (fun h0 => hτ i hi (V.eq_zero _ h0))
    · rw [hout i hi]; exact one_pos
  rw [Finset.sup_lt_iff (by simp)]
  simp only [Finset.mem_univ, true_implies]
  constructor
  · intro h i hi
    obtain ⟨w, hw, hxi⟩ := hx i hi
    have := (div_lt_one (hpos i)).1 (h i)
    rw [hin i hi, hxi] at this
    rw [hxi]
    exact sameLeadingTerm_of_untiltNorm_sub_lt V hN hξ hξ' (hτ i hi) hw this
  · intro h i
    apply (div_lt_one (hpos i)).2
    by_cases hi : i ∈ xs
    · obtain ⟨w, hw, hxi⟩ := hx i hi
      have := h i hi
      rw [hxi] at this
      rw [hin i hi, hxi]
      exact untiltNorm_sub_lt_of_sameLeadingTerm V hN hξ hξ' _ hw this
    · rw [hout i hi]
      exact untiltNorm_lt_one_of_v_coeff_zero_lt_one V hN hξ' _ (hcen i)

omit hN in
theorem ne_zero_of_prod_pow_ne_zero {n : ℕ} {α : Fin n → ℕ} {τ₀ : Fin n → O} (h : ∏ i, τ₀ i ^ α i ≠ 0) (i : Fin n)
    (hα : 1 ≤ α i) : τ₀ i ≠ 0 := fun h0 =>
  h (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0]; exact zero_pow (by omega)))

end OpenBallLeadingTerms

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.OpenBallLeadingTerms in
theorem openBallIffSameLeadingTerms (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] :
    OpenBallIffSameLeadingTerms V n S := by
  intro C j j' τ₀ τ₀' hj hj' hc
  have hN := ChartDistanceProperties.untiltNormIsValuation V
  have hξ := GaussNormBallPoints.liftEquationIsDistinguished V n S C j τ₀ hj
  have hξ' := GaussNormBallPoints.liftEquationIsDistinguished V n S C j' τ₀' hj'
  obtain ⟨ϖ, hϖ, hs⟩ := UntiltNormEstimates.exists_sub_mem_span_of_isNear hc
  unfold chartDistance
  apply sup_untiltNorm_div_lt_one_iff_sameLeadingTerm V hN hξ hξ' C.xs (fun i => j (C.coord i)) (fun i => j' (C.coord i))
    (fun i => untiltNorm V (j' (C.definingEquation p)) (j (C.logFactor i))) τ₀ hj.1
    (fun i hi => ne_zero_of_prod_pow_ne_zero hj.2.1 i (C.α_pos i hi))
  · intro i hi
    obtain ⟨w, hw, he⟩ := hj.1 i hi
    simp only [StrictLogChart.logFactor, if_pos hi, he]
    exact untiltNorm_teichmuller_mul_unit V hN hξ' _ hw
  · intro i hi
    simp only [StrictLogChart.logFactor, if_neg hi, map_one]
    exact (hN _ hξ').2.2.2.2.2.2.2.2.2.1 1 isUnit_one
  · intro i
    exact v_coeff_zero_lt_one_of_untiltNorm_lt_one V hN hξ' _ ((BallRadius.untiltNorm_le_of_mem_span V (hs (C.coord i))).trans_lt hϖ)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
