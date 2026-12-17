import LargeCharacteristic.LimitLemma.CentreTheorem
import LargeCharacteristic.LimitLemma.RootTest
import LargeCharacteristic.LimitLemma.TraceStep

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries
open scoped ENNReal NNReal

universe u

theorem propositionZ_main {p n : ℕ} [Fact p.Prime] {g : Gauge (n + 2)} {S : Setting.{u} p (n + 2)}
    (hG : ConditionG (n + 2) g.c p) (hw : ∀ i, 0 < S.centre.w i) (P : ProjectedData g S)
    (heta : 0 < P.eta) (sc : P.ScaleData) (pr : P.ScalePair sc) (ε₀ : ℝ)
    (hZ : gaugeC0 * max sc.Xs (P.deltaLow / p) < P.Z0) (hε : 0 < ε₀)
    (hε₁ : ε₀ ≤ gaugeC0 * max sc.Xs (P.deltaLow / p) / 10)
    (hε₂ : ε₀ ≤ sc.Xs * (⨅ i, P.b i) / (4 * S.maxWeight))
    (hZa : (P.Z0 : ℝ) ≤ pr.Za) (hZa' : (pr.Za : ℝ) < P.Z0 + ε₀) (hB : pr.ConditionBPrime) :
    ∃ (c : MvPowerSeries (Fin (n + 1)) S.k) (hc : constantCoeff c = 0),
      S.Dominates (P.centreV (P.Z0 - ε₀).toNNReal c hc) := by
  have h : P.HypZ sc pr ε₀ := ⟨hG, heta, hZ, hε, hε₁, hε₂, hZa, hZa', hB, hw⟩
  obtain ⟨D⟩ := h.exists_weierstrassData
  obtain ⟨RC⟩ := D.exists_rootCluster h
  obtain ⟨a0, ha0, c, hc, hR⟩ :=
    RC.exists_close h (P.exists_trace_series hG hw heta pr hB)
  have hc' : constantCoeff (pr.c0 + c) = 0 := by
    rw [map_add, pr.constantCoeff_c0, hc, add_zero]
  exact ⟨pr.c0 + c, hc', RC.dominates_of_close h a0 ha0 c hc hR hc'⟩

end LimitLemma

end LargeCharacteristic
