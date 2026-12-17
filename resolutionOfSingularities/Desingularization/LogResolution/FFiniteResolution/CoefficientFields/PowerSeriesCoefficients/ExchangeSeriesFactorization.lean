import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.DominantIndexAndPotential
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.StepCompletionInclusions
open scoped NNReal
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeSeries

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.StrassmannPreparation Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominantIndex Desingularization.LogResolution.GoodCharts

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem isLastDominantIndex_one {r : ℝ≥0} : IsLastDominantIndex w r (1 : PowerSeries Ω) 0 1 := by
  refine ⟨by simp, fun i => ?_, fun i hi => ?_⟩
  · rw [PowerSeries.coeff_one]
    split_ifs with h
    · subst h; simp
    · simp
  · rw [PowerSeries.coeff_one, if_neg (by omega)]
    simp

theorem isLastDominantIndex_pow_of_index_one {r s : ℝ≥0} (hr : 0 < r) {G : PowerSeries Ω} (hG : IsLastDominantIndex w r G 1 s) (k : ℕ) :
    IsLastDominantIndex w r (G ^ k) k (s ^ k) := by
  have hs := LastDominantIndex.pos_of_isLastDominantIndex hG
  induction k with
  | zero => simpa using (isLastDominantIndex_one (w := w) (r := r))
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact LastDominantIndex.isLastDominantIndex_mul hr (pow_pos hs k) hs ih hG

theorem eq_zero_of_valuation_coeff_mul_pow_le_zero {r : ℝ≥0} (hr : 0 < r) {A : PowerSeries Ω}
    (h : ∀ i, w (PowerSeries.coeff i A) * r ^ i ≤ 0) : A = 0 := by
  ext i
  have h1 := h i
  have : w (PowerSeries.coeff i A) = 0 := by
    by_contra hne
    have : 0 < w (PowerSeries.coeff i A) * r ^ i :=
      mul_pos (lt_of_le_of_ne zero_le (Ne.symm hne)) (pow_pos hr i)
    exact absurd h1 (not_le.2 this)
  simpa using this

theorem isLastDominantIndex_sum {r : ℝ≥0} (hr : 0 < r) (T : ℕ → PowerSeries Ω) (v : ℕ → ℝ≥0) (K k : ℕ) (hk : k ≤ K)
    (hTk : IsLastDominantIndex w r (T k) k (v k)) (hT : ∀ i ≤ K, T i = 0 ∨ IsLastDominantIndex w r (T i) i (v i))
    (hle : ∀ i ≤ K, v i ≤ v k) (hlt : ∀ i ≤ K, k < i → v i < v k) :
    IsLastDominantIndex w r (∑ i ∈ Finset.range (K + 1), T i) k (v k) := by
  have hM := LastDominantIndex.pos_of_isLastDominantIndex hTk
  have rp : ∀ i, 0 < r ^ i := fun i => pow_pos hr i
  have hmem : k ∈ Finset.range (K + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hk)
  rw [← Finset.add_sum_erase _ _ hmem]
  refine LastDominantIndex.isLastDominantIndex_add hr hTk (fun n => ?_) (fun n hn => ?_)
  · rw [map_sum, ← le_div_iff₀ (rp n)]
    refine Valuation.map_sum_le w (fun i hi => ?_)
    obtain ⟨hik, hiK⟩ := Finset.mem_erase.1 hi
    have hiK' : i ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hiK)
    rw [le_div_iff₀ (rp n)]
    rcases hT i hiK' with h0 | ht
    · rw [h0]; simp
    · exact (ht.2.1 n).trans (hle i hiK')
  · rw [map_sum, ← lt_div_iff₀ (rp n)]
    refine Valuation.map_sum_lt w (div_pos hM (rp n)).ne' (fun i hi => ?_)
    obtain ⟨hik, hiK⟩ := Finset.mem_erase.1 hi
    have hiK' : i ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hiK)
    rw [lt_div_iff₀ (rp n)]
    rcases hT i hiK' with h0 | ht
    · rw [h0]; simpa using hM
    · rcases lt_or_gt_of_ne hik with h | h
      · exact lt_of_lt_of_le (ht.2.2 n (lt_of_lt_of_le h hn)) (hle i hiK')
      · exact lt_of_le_of_lt (ht.2.1 n) (hlt i hiK' h)

variable (H : Set Ω)

def CoeffsIn (F : PowerSeries Ω) : Prop := ∀ i, PowerSeries.coeff i F ∈ H

variable (R : Subring Ω)

theorem coeffsIn_zero : CoeffsIn (adicCompletion w R) (0 : PowerSeries Ω) := fun i => by
  simpa using AdicCompletionMembership.mem_adicCompletion_of_mem w R R.zero_mem

theorem coeffsIn_one : CoeffsIn (adicCompletion w R) (1 : PowerSeries Ω) := fun i => by
  rw [PowerSeries.coeff_one]
  split_ifs
  · exact AdicCompletionMembership.mem_adicCompletion_of_mem w R R.one_mem
  · exact AdicCompletionMembership.mem_adicCompletion_of_mem w R R.zero_mem

theorem coeffsIn_add {F G : PowerSeries Ω} (hF : CoeffsIn (adicCompletion w R) F) (hG : CoeffsIn (adicCompletion w R) G) :
    CoeffsIn (adicCompletion w R) (F + G) := fun i => by
  rw [map_add]; exact AdicCompletionMembership.add_mem_adicCompletion w R (hF i) (hG i)

theorem coeffsIn_mul {F G : PowerSeries Ω} (hF : CoeffsIn (adicCompletion w R) F) (hG : CoeffsIn (adicCompletion w R) G) :
    CoeffsIn (adicCompletion w R) (F * G) := fun i => by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_induction _ (· ∈ adicCompletion w R) (fun a b ha hb => AdicCompletionMembership.add_mem_adicCompletion w R ha hb)
    (AdicCompletionMembership.mem_adicCompletion_of_mem w R R.zero_mem) (fun q _ => StepCompletionInclusions.mul_mem_adicCompletion w R (hF q.1) (hG q.2))

theorem coeffsIn_pow {F : PowerSeries Ω} (hF : CoeffsIn (adicCompletion w R) F) (k : ℕ) :
    CoeffsIn (adicCompletion w R) (F ^ k) := by
  induction k with
  | zero => simpa using coeffsIn_one R
  | succ k ih => rw [pow_succ]; exact coeffsIn_mul R ih hF

theorem coeffsIn_sum (s : Finset ℕ) (T : ℕ → PowerSeries Ω) (hT : ∀ i ∈ s, CoeffsIn (adicCompletion w R) (T i)) :
    CoeffsIn (adicCompletion w R) (∑ i ∈ s, T i) :=
  Finset.sum_induction _ (CoeffsIn (adicCompletion w R)) (fun a b ha hb => coeffsIn_add R ha hb) (coeffsIn_zero R) hT

end

variable {p : ℕ} [Fact p.Prime]

variable (p) in
def ExistsExchangeSeriesFactorization : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), StepHypotheses σ j a rc → HasNextFieldInvariants σ.toUniformizationState rc →
    ∀ ch : CoordinateChart p w (groundImage σ.toUniformizationState rc) (imageAdjoinField σ.toUniformizationState rc), IsNextChart σ.toUniformizationState rc ch →
    ∀ (ψ0 : Ω) (uu : ℕ → Ω) (K : ℕ) (Pk : ℕ → Polynomial Ω), IsWeierstrassFactorization p w σ rc ψ0 uu K Pk →
    ∀ β : Ω, β ^ p ^ rc.j = (rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j →
      ∃ (E Gt : PowerSeries Ω) (A : ℕ → PowerSeries Ω) (γ : ℝ≥0),
        CoeffsIn (adicCompletion w ch.ambientSubring) E ∧ CoeffsIn (adicCompletion w ch.ambientSubring) Gt ∧ (∀ k, CoeffsIn (adicCompletion w ch.ambientSubring) (A k)) ∧
        IsLastDominantIndex w (w (nextCoord σ.toUniformizationState rc)) E 0 γ ∧
        IsLastDominantIndex w (w (nextCoord σ.toUniformizationState rc)) Gt 1
          (w (((σ.U - rc.c) / rc.b) ^ p ^ rc.j - (rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j)) ∧
        (∀ k ≤ K, (∀ i, w (PowerSeries.coeff i (A k)) * w (nextCoord σ.toUniformizationState rc) ^ i ≤ w ((Pk k).eval β)) ∧
          (0 < w ((Pk k).eval β) → IsLastDominantIndex w (w (nextCoord σ.toUniformizationState rc)) (A k) 0 (w ((Pk k).eval β)))) ∧
        ValuationHasSum w (fun i => PowerSeries.coeff i (E * ∑ k ∈ Finset.range (K + 1), A k * Gt ^ k) *
          nextCoord σ.toUniformizationState rc ^ i) ψ

theorem reexpansionIndexEqDominantIndex_of_exchangeSeries (hS : ExistsExchangeSeriesFactorization.{u} p) : ReexpansionIndexEqDominantIndex.{u} p := by
  intro Ω _ _ _ w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH hF ch hCh ψ0 uu K Pk hL β k hβ hk
  obtain ⟨E, Gt, A, γ, hEc, hGc, hAc, hEt, hGt, hA, hsum⟩ :=
    hS Ω w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH hF ch hCh ψ0 uu K Pk hL β hβ
  set r := w (nextCoord σ.toUniformizationState rc) with hr_def
  set s := w (((σ.U - rc.c) / rc.b) ^ p ^ rc.j - (rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j) with hs_def
  have htr : Transcendental (imageAdjoinField σ.toUniformizationState rc) (nextCoord σ.toUniformizationState rc) := hF.2.2.2.2.2.2.2.2.2.2.2.1
  have hU0 : nextCoord σ.toUniformizationState rc ≠ 0 := by
    intro h0
    apply htr
    rw [h0]
    exact isAlgebraic_zero
  have hr : 0 < r := lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff w).2 hU0))
  have hs : 0 < s := LastDominantIndex.pos_of_isLastDominantIndex hGt
  set F := E * ∑ k ∈ Finset.range (K + 1), A k * Gt ^ k with hF_def
  set v : ℕ → ℝ≥0 := fun i => w ((Pk i).eval β) * s ^ i with hv
  have hT : ∀ i ≤ K, A i * Gt ^ i = 0 ∨ IsLastDominantIndex w r (A i * Gt ^ i) i (v i) := by
    intro i hi
    by_cases hp : 0 < w ((Pk i).eval β)
    · right
      have := LastDominantIndex.isLastDominantIndex_mul hr hp (pow_pos hs i) ((hA i hi).2 hp) (isLastDominantIndex_pow_of_index_one hr hGt i)
      simpa using this
    · left
      have h0 : w ((Pk i).eval β) = 0 := le_antisymm (not_lt.1 hp) zero_le
      have hA0 : A i = 0 := eq_zero_of_valuation_coeff_mul_pow_le_zero hr (fun n => h0 ▸ (hA i hi).1 n)
      rw [hA0, zero_mul]
  have hkK := hk.1
  have hle : ∀ i ≤ K, v i ≤ v k := hk.2.1
  have hlt : ∀ i ≤ K, k < i → v i < v k := hk.2.2
  by_cases hM : 0 < v k
  · have hpk : 0 < w ((Pk k).eval β) := by
      by_contra h
      have h0 : w ((Pk k).eval β) = 0 := le_antisymm (not_lt.1 h) zero_le
      simp [hv, h0] at hM
    have hTk : IsLastDominantIndex w r (A k * Gt ^ k) k (v k) := by
      have := LastDominantIndex.isLastDominantIndex_mul hr hpk (pow_pos hs k) ((hA k hkK).2 hpk) (isLastDominantIndex_pow_of_index_one hr hGt k)
      simpa using this
    have hsumT := isLastDominantIndex_sum hr (fun i => A i * Gt ^ i) v K k hkK hTk hT hle hlt
    have hγ := LastDominantIndex.pos_of_isLastDominantIndex hEt
    have hFt : IsLastDominantIndex w r F (0 + k) (γ * v k) := LastDominantIndex.isLastDominantIndex_mul hr hγ hM hEt hsumT
    rw [zero_add] at hFt
    have hFc : CoeffsIn (adicCompletion w ch.ambientSubring) F := coeffsIn_mul ch.ambientSubring hEc (coeffsIn_sum ch.ambientSubring _ _ (fun i _ =>
        coeffsIn_mul ch.ambientSubring (hAc i) (coeffsIn_pow ch.ambientSubring hGc i)))
    have hr1 : r < 1 := valuation_nextCoord_lt_one σ j a rc hH.2.2.1.1.1
    have htail : ∀ ε : ℝ≥0, 0 < ε → ∃ J, ∀ i, J ≤ i → w (PowerSeries.coeff i F) * r ^ i < ε := by
      intro ε hε
      obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one hε hr1
      refine ⟨J, fun i hi => ?_⟩
      have h1 : w (PowerSeries.coeff i F) ≤ 1 :=
        AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w ch.ambientSubring (fun x => valuation_le_one_of_mem_ambientSubring ch x.2) (hFc i)
      calc w (PowerSeries.coeff i F) * r ^ i ≤ 1 * r ^ J :=
            mul_le_mul' h1 (pow_le_pow_of_le_one zero_le hr1.le hi)
        _ = r ^ J := one_mul _
        _ < ε := hJ
    refine ⟨fun i => PowerSeries.coeff i F, fun i => hFc i, hsum, ?_⟩
    · have hmk : PowerSeries.mk (fun i => PowerSeries.coeff i F) = F := by ext i; simp
      refine isStrassmannIndex_of_isLastDominantIndex (γ := γ * v k) ?_ htail
      rw [hmk]; exact hFt
  · exfalso
    have hv0 : ∀ i ≤ K, v i = 0 := fun i hi => le_antisymm ((hle i hi).trans (not_lt.1 hM)) zero_le
    have hsum0 : ∑ i ∈ Finset.range (K + 1), A i * Gt ^ i = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have hi' : i ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rcases hT i hi' with h | h
      · exact h
      · have := LastDominantIndex.pos_of_isLastDominantIndex h
        rw [hv0 i hi'] at this
        exact absurd this (lt_irrefl 0)
    have hF0 : F = 0 := by rw [hF_def, hsum0, mul_zero]
    have hz : ValuationHasSum w (fun i => PowerSeries.coeff i F * nextCoord σ.toUniformizationState rc ^ i) 0 := by
      rw [hF0]
      intro ε hε
      exact ⟨0, fun M _ => by simpa using hε⟩
    exact hψ (ValuationSummation.valuationHasSum_unique w hsum hz)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeSeries

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeSeries

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.StrassmannPreparation Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominantIndex Desingularization.LogResolution.GoodCharts

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem valuation_nextCoord_eq_exchangeIncrement (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState)
    (hC : ExchangeStepData p w σ j a rc) : w (nextCoord σ.toUniformizationState rc) = w rc.δ₀ := by
  have hδ := valuation_exchangeIncrement_lt_one σ j a rc hC
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hHa, hL⟩ := hC
  obtain ⟨-, -, -, hS, -⟩ := hL
  have hsw := substitution_exchangeCoord_eq σ.toUniformizationState rc hHa hS
  have h1 : w (1 + rc.δ₀) = 1 := by
    rw [add_comm, Valuation.map_add_eq_of_lt_right w (by rw [map_one]; exact hδ), map_one]
  unfold nextCoord
  cases hl : rc.wlog
  · simp only [hl, Bool.false_eq_true, if_false] at hsw ⊢
    rw [hsw, show (rc.wc : Ω) - ((rc.wc : Ω) + 1 * rc.δ₀) = -rc.δ₀ by ring, Valuation.map_neg]
  · simp only [hl, if_true] at hsw ⊢
    have hw0 : (rc.wc : Ω) ≠ 0 := by
      rcases hHa.2.2.2.1 with ⟨_, i, hi⟩ | ⟨hf, _⟩
      · rw [hi]; exact fun h => rc.Sp.chart.2.1.1 i (Subtype.ext h)
      · rw [hl] at hf; exact absurd hf (by decide)
    have h10 : (1 + rc.δ₀) ≠ 0 := by intro h; rw [h, map_zero] at h1; exact zero_ne_one h1
    rw [hsw, show (rc.wc : Ω) + (rc.wc : Ω) * rc.δ₀ = (rc.wc : Ω) * (1 + rc.δ₀) by ring,
      div_mul_cancel_left₀ hw0, show (1 + rc.δ₀)⁻¹ - 1 = -rc.δ₀ / (1 + rc.δ₀) by field_simp; ring,
      map_div₀, Valuation.map_neg, h1, div_one]

theorem exchangeSeries_coeffsIn_and_isLastDominantIndex_one (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState)
    (hC : ExchangeStepData p w σ j a rc) (hX : HassePreservingTwistNearId p w σ rc)
    (ch : CoordinateChart p w (groundImage σ.toUniformizationState rc) (imageAdjoinField σ.toUniformizationState rc)) (hCh : IsNextChart σ.toUniformizationState rc ch)
    (hr0 : 0 < w (nextCoord σ.toUniformizationState rc))
    (e : ℕ → rc.Sp.ambientSubring) (he : ∀ i, (e i : Ω) = rc.DDw i ((rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j)) :
    CoeffsIn (adicCompletion w ch.ambientSubring) (PowerSeries.C (((σ.U - rc.c) / rc.b) ^ p ^ rc.j) -
        PowerSeries.mk (fun i => rc.sig (e i))) ∧
    IsLastDominantIndex w (w (nextCoord σ.toUniformizationState rc)) (PowerSeries.C (((σ.U - rc.c) / rc.b) ^ p ^ rc.j) -
        PowerSeries.mk (fun i => rc.sig (e i))) 1
      (w (((σ.U - rc.c) / rc.b) ^ p ^ rc.j - (rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j)) := by
  have hr := valuation_nextCoord_eq_exchangeIncrement σ j a rc hC
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hHa, hL⟩ := hC
  obtain ⟨ha', hh, hh0, hS, hSa, hδh, hprod⟩ := hL
  have hsig_mem : ∀ g : rc.Sp.ambientSubring, rc.sig g ∈ ch.ambientSubring := fun g => hCh.1 ⟨g, rfl⟩
  have hT1 : ((σ.U - rc.c) / rc.b) ∈ ch.ambientSubring := hCh.2.1
  have hcoef : ∀ i, PowerSeries.coeff i (PowerSeries.C (((σ.U - rc.c) / rc.b) ^ p ^ rc.j) -
      PowerSeries.mk (fun i => rc.sig (e i))) =
      (if i = 0 then ((σ.U - rc.c) / rc.b) ^ p ^ rc.j else 0) - rc.sig (e i) := by
    intro i
    rw [map_sub, PowerSeries.coeff_C, PowerSeries.coeff_mk]
  refine ⟨fun i => ?_, ?_⟩
  · rw [hcoef]
    refine AdicCompletionMembership.mem_adicCompletion_of_mem w ch.ambientSubring (ch.ambientSubring.sub_mem ?_ (hsig_mem _))
    split_ifs
    · exact ch.ambientSubring.pow_mem hT1 _
    · exact ch.ambientSubring.zero_mem
  have e0 : e 0 = ⟨_, ha'⟩ := Subtype.ext (by rw [he]; exact hHa.1 _ (AdicCompletionMembership.mem_adicCompletion_of_mem w _ ha'))
  have hs0 : rc.sig (e 0) = ((σ.U - rc.c) / rc.b) ^ p ^ rc.j := by
    rw [e0]; exact ValuationSummation.valuationHasSum_unique w (hS ⟨_, ha'⟩) hSa
  have hw1 : w (rc.sig (e 1)) = w rc.h := by
    have h1 : (e 1 : Ω) = rc.h := by rw [he, hh]
    rw [Valuation.map_eq_of_sub_lt w (lt_of_le_of_lt (hX.2 (e 1)) (by rw [h1]; exact hδh)), h1]
  set r := w (nextCoord σ.toUniformizationState rc)
  have hrh : r < w rc.h := hr ▸ hδh
  have hr1 : r ≤ 1 := le_of_lt (lt_of_lt_of_le hrh (by
    have := hX.2 (e 1)
    have hle := valuation_le_one_of_mem_ambientSubring rc.Sp (e 1).2
    rw [show ((e 1 : rc.Sp.ambientSubring) : Ω) = rc.h by rw [he, hh]] at hle
    exact hle))
  have hval : w rc.h * r =
      w (((σ.U - rc.c) / rc.b) ^ p ^ rc.j - (rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j) := by
    rw [← hprod, hr, mul_comm]
  have hbig : ∀ i, 2 ≤ i → w (PowerSeries.coeff i (PowerSeries.C (((σ.U - rc.c) / rc.b) ^ p ^ rc.j) -
      PowerSeries.mk (fun i => rc.sig (e i)))) * r ^ i <
      w (((σ.U - rc.c) / rc.b) ^ p ^ rc.j - (rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j) := by
    intro i hi
    rw [hcoef, if_neg (by omega), zero_sub, Valuation.map_neg, ← hval]
    have hle : w (rc.sig (e i)) ≤ 1 := valuation_le_one_of_mem_ambientSubring ch (hsig_mem _)
    calc w (rc.sig (e i)) * r ^ i ≤ 1 * r ^ 2 := mul_le_mul' hle (pow_le_pow_of_le_one zero_le hr1 hi)
      _ = r * r := by ring
      _ < w rc.h * r := mul_lt_mul_of_pos_right hrh hr0
  refine ⟨?_, fun i => ?_, fun i hi => hbig i hi⟩
  · rw [hcoef, if_neg one_ne_zero, zero_sub, Valuation.map_neg, hw1, pow_one, hval]
  · rcases Nat.lt_or_ge i 2 with h | h
    · interval_cases i
      · rw [hcoef, if_pos rfl, hs0, sub_self, map_zero, zero_mul]; exact zero_le
      · rw [hcoef, if_neg one_ne_zero, zero_sub, Valuation.map_neg, hw1, pow_one, hval]
    · exact (hbig i h).le

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeSeries

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeSeries

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeFieldConditions Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.StrassmannPreparation Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominantIndex Desingularization.LogResolution.GoodCharts

variable {p : ℕ} [Fact p.Prime]

theorem valuation_nextCoord_pos {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0} {κ₀ : Subfield Ω} {K₀ : Set Ω}
    {n₀ r₀ d₀ : ℕ} {ψ : Ω} (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) (hF : HasNextFieldInvariants σ rc) :
    0 < w (nextCoord σ rc) := by
  have htr : Transcendental (imageAdjoinField σ rc) (nextCoord σ rc) := hF.2.2.2.2.2.2.2.2.2.2.2.1
  have hU0 : nextCoord σ rc ≠ 0 := by
    intro h0
    apply htr
    rw [h0]
    exact isAlgebraic_zero
  exact lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff w).2 hU0))

variable (p) in
def ExistsFactorizationWithTaylorShift : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), StepHypotheses σ j a rc → HasNextFieldInvariants σ.toUniformizationState rc →
    ∀ ch : CoordinateChart p w (groundImage σ.toUniformizationState rc) (imageAdjoinField σ.toUniformizationState rc), IsNextChart σ.toUniformizationState rc ch →
    ∀ (ψ0 : Ω) (uu : ℕ → Ω) (K : ℕ) (Pk : ℕ → Polynomial Ω), IsWeierstrassFactorization p w σ rc ψ0 uu K Pk →
    ∀ β : Ω, β ^ p ^ rc.j = (rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j →
    ∀ e : ℕ → rc.Sp.ambientSubring, (∀ i, (e i : Ω) = rc.DDw i ((rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j)) →
      ∃ (E : PowerSeries Ω) (A : ℕ → PowerSeries Ω) (γ : ℝ≥0),
        CoeffsIn (adicCompletion w ch.ambientSubring) E ∧ (∀ k, CoeffsIn (adicCompletion w ch.ambientSubring) (A k)) ∧
        IsLastDominantIndex w (w (nextCoord σ.toUniformizationState rc)) E 0 γ ∧
        (∀ k ≤ K, (∀ i, w (PowerSeries.coeff i (A k)) * w (nextCoord σ.toUniformizationState rc) ^ i ≤ w ((Pk k).eval β)) ∧
          (0 < w ((Pk k).eval β) → IsLastDominantIndex w (w (nextCoord σ.toUniformizationState rc)) (A k) 0 (w ((Pk k).eval β)))) ∧
        ValuationHasSum w (fun i => PowerSeries.coeff i (E * ∑ k ∈ Finset.range (K + 1), A k *
          (PowerSeries.C (((σ.U - rc.c) / rc.b) ^ p ^ rc.j) - PowerSeries.mk (fun i => rc.sig (e i))) ^ k) *
          nextCoord σ.toUniformizationState rc ^ i) ψ

theorem existsExchangeSeriesFactorization_of_taylorShift (h : ExistsFactorizationWithTaylorShift.{u} p) : ExistsExchangeSeriesFactorization.{u} p := by
  intro Ω _ _ _ w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH hF ch hCh ψ0 uu K Pk hL β hβ
  have hC : ExchangeStepData p w σ j a rc := hH.2.2.1.1.1
  have hX : HassePreservingTwistNearId p w σ rc := hH.2.2.2
  have ha' : (rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j ∈ rc.Sp.ambientSubring := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hL'⟩ := hC
    exact hL'.1
  let e : ℕ → rc.Sp.ambientSubring := fun i => ⟨_, hX.1 i _ ha'⟩
  have he : ∀ i, (e i : Ω) = rc.DDw i ((rc.a - rc.c ^ p ^ rc.j) / rc.b ^ p ^ rc.j) := fun i => rfl
  obtain ⟨E, A, γ, hEc, hAc, hEt, hA, hsum⟩ :=
    h Ω w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH hF ch hCh ψ0 uu K Pk hL β hβ e he
  obtain ⟨hGc, hGt⟩ := exchangeSeries_coeffsIn_and_isLastDominantIndex_one σ j a rc hC hX ch hCh (valuation_nextCoord_pos σ.toUniformizationState rc hF) e he
  exact ⟨E, _, A, γ, hEc, hGc, hAc, hEt, hGt, hA, hsum⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeSeries

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeSeries

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.GoodCharts Polynomial

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem isLastDominantIndex_pow {r : ℝ≥0} (hr : 0 < r) {F : PowerSeries Ω} {n : ℕ} {γ : ℝ≥0} (hF : IsLastDominantIndex w r F n γ) (m : ℕ) :
    IsLastDominantIndex w r (F ^ m) (m * n) (γ ^ m) := by
  have hγ := LastDominantIndex.pos_of_isLastDominantIndex hF
  induction m with
  | zero => simpa using (isLastDominantIndex_one (w := w) (r := r))
  | succ m ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact LastDominantIndex.isLastDominantIndex_mul hr (pow_pos hγ m) hγ ih hF

theorem isLastDominantIndex_zero_of_pow {r : ℝ≥0} (hr : 0 < r) (hr1 : r < 1) {F : PowerSeries Ω}
    (h1 : ∀ i, w (PowerSeries.coeff i F) ≤ 1)
    {m : ℕ} (hm : 0 < m) {π : ℝ≥0} (hF : IsLastDominantIndex w r (F ^ m) 0 (π ^ m)) : IsLastDominantIndex w r F 0 π := by
  have hΓ := LastDominantIndex.pos_of_isLastDominantIndex hF
  have hF0 : F ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne'] at hF
    have := hF.1
    simp at this
    exact hΓ.ne this
  obtain ⟨n, γ, hγ, ht⟩ := LastDominantIndex.exists_isLastDominantIndex_powerSeries hr hr1 hF0 h1
  obtain ⟨hn, hv⟩ := LastDominantIndex.isLastDominantIndex_unique (isLastDominantIndex_pow hr ht m) hF
  have hn0 : n = 0 := by
    rcases Nat.mul_eq_zero.1 hn with h | h
    · omega
    · exact h
  have hγπ : γ = π := by
    rcases lt_trichotomy γ π with h | h | h
    · exact absurd hv (ne_of_lt (pow_lt_pow_left₀ h zero_le hm.ne'))
    · exact h
    · exact absurd hv (ne_of_gt (pow_lt_pow_left₀ h zero_le hm.ne'))
  subst hn0; subst hγπ; exact ht

theorem isLastDominantIndex_zero_sum_mul_pow {r s : ℝ≥0} (hr : 0 < r) (N : ℕ → PowerSeries Ω) (ν : ℕ → ℝ≥0) (G : PowerSeries Ω)
    (hG : IsLastDominantIndex w r G 1 s) (D : ℕ) (hD : 0 < D) (h0 : IsLastDominantIndex w r (N 0) 0 (ν 0))
    (hN : ∀ i, 1 ≤ i → N i = 0 ∨ IsLastDominantIndex w r (N i) 0 (ν i)) (hlt : ∀ i, 1 ≤ i → ν i * s ^ i < ν 0) :
    IsLastDominantIndex w r (∑ i ∈ Finset.range D, N i * G ^ i) 0 (ν 0) := by
  have hM := LastDominantIndex.pos_of_isLastDominantIndex h0
  have hs := LastDominantIndex.pos_of_isLastDominantIndex hG
  have rp : ∀ i, 0 < r ^ i := fun i => pow_pos hr i
  have hmem : 0 ∈ Finset.range D := Finset.mem_range.2 hD
  rw [← Finset.add_sum_erase _ _ hmem, pow_zero, mul_one]
  have hterm : ∀ i ∈ (Finset.range D).erase 0, ∀ n,
      w (PowerSeries.coeff n (N i * G ^ i)) * r ^ n < ν 0 := by
    intro i hi n
    have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.2 (Finset.mem_erase.1 hi).1
    rcases hN i hi1 with hz | ht
    · rw [hz, zero_mul]; simpa using hM
    · have := LastDominantIndex.isLastDominantIndex_mul hr (LastDominantIndex.pos_of_isLastDominantIndex ht) (pow_pos hs i) ht (isLastDominantIndex_pow_of_index_one hr hG i)
      exact lt_of_le_of_lt (this.2.1 n) (hlt i hi1)
  refine LastDominantIndex.isLastDominantIndex_add hr h0 (fun n => ?_) (fun n _ => ?_)
  · rw [map_sum, ← le_div_iff₀ (rp n)]
    exact Valuation.map_sum_le w (fun i hi => ((lt_div_iff₀ (rp n)).2 (hterm i hi n)).le)
  · rw [map_sum, ← lt_div_iff₀ (rp n)]
    exact Valuation.map_sum_lt w (div_pos hM (rp n)).ne'
      (fun i hi => (lt_div_iff₀ (rp n)).2 (hterm i hi n))

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeSeries
