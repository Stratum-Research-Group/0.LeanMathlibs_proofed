import LargeCharacteristic.LimitLemma.EndOfInduction
import LargeCharacteristic.LimitLemma.GoodReduction

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries
open scoped ENNReal NNReal

universe u

theorem limitLemma_aux {p : ℕ} [Fact p.Prime] (n : ℕ) :
    ∀ (g : Gauge (n + 1)) (S : Setting.{u} p (n + 1)), ConditionG (n + 1) g.c p →
      (∀ i, 0 < S.centre.w i) → LimitConclusion g S := by
  induction n with
  | zero => intro g S _ hw; exact limitConclusion_one g S hw
  | succ n ih =>
    intro g S₀ hG hw
    have hG' : ConditionG (n + 1) (tailGauge g).c p := ((conditionG_add_two n g.c p).1 hG).1
    obtain ⟨S, D, ⟨P⟩⟩ :=
      exists_projectedData g hG S₀ hw (fun S' hw' => ih (tailGauge g) S' hG' hw')
    have hB : S₀.BaseChange S := ⟨D.toBaseChangeData⟩
    have hout : EndOutput g S := by
      have heta0 : 0 ≤ P.eta := by unfold ProjectedData.eta; linarith [P.be1_le]
      rcases heta0.eq_or_lt with h | h
      · exact P.endOutput_of_eta_eq_zero hG D hw h.symm
      · by_cases h' : P.eta ≤ 10 * P.deltaLow
        · exact P.endOutput_of_eta_le hG D hw h h'
        · exact P.endOutput_of_lt_eta hG D hw (lt_of_not_ge h')
    obtain ⟨V, lb, hV, hlb, hmax, hpsi⟩ := hout
    obtain ⟨V₀, hV₀w, hV₀, hlb₀⟩ := hB.descend hw hV lb hlb
    have hne : ∀ i, V₀.Y i ≠ 0 := fun i h =>
      V₀.isParameters.linearIndependent.ne_zero i (by rw [h]; funext t; simp [linearPart])
    have hlbR : ∀ i, lb i ≤ (S₀.ubar (V₀.Y i)).toReal := fun i =>
      (ENNReal.ofReal_le_iff_le_toReal (S₀.ubar_ne_top (hne i))).1 (hlb₀ i)
    have hdef : S₀.defect V₀.Y ≤ ∑ i, S₀.centre.w i - ∑ i, lb i := by
      unfold Setting.defect
      linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hlbR i]
    have hκ : 0 ≤ gaugeKappa (n + 1 + 1) * g.c (Fin.last (n + 1)) :=
      mul_nonneg (gaugeKappa_pos _).le (g.pos _).le
    have hw₀V : V₀.w = V.w := hV₀w
    refine ⟨V₀, hV₀, fun i => ?_, ?_⟩
    · rw [hw₀V, ← hB.maxWeight_eq]
      exact hmax i
    · rw [hw₀V, ← hB.psi_eq g]
      rw [hB.sum_weights_eq] at hpsi
      have := mul_le_mul_of_nonneg_left hdef hκ
      linarith

theorem limitLemma {p n : ℕ} [Fact p.Prime] (g : Gauge (n + 1)) (S : Setting.{u} p (n + 1))
    (hG : ConditionG (n + 1) g.c p) (hw : ∀ i, 0 < S.centre.w i) : LimitConclusion g S :=
  limitLemma_aux n g S hG hw

end LimitLemma

end LargeCharacteristic

end
