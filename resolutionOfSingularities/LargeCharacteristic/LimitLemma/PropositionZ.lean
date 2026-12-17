import LargeCharacteristic.LimitLemma.PropositionZMain

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries
open scoped ENNReal NNReal

universe u

theorem propositionZ {p n : ℕ} [Fact p.Prime] {g : Gauge (n + 2)} {S : Setting.{u} p (n + 2)}
    (hG : ConditionG (n + 2) g.c p) (hw : ∀ i, 0 < S.centre.w i) (P : ProjectedData g S)
    (heta : 0 < P.eta) (sc : P.ScaleData) (pr : P.ScalePair sc) (ε₀ : ℝ)
    (hZ : gaugeC0 * max sc.Xs (P.deltaLow / p) < P.Z0) (hε : 0 < ε₀)
    (hε₁ : ε₀ ≤ gaugeC0 * max sc.Xs (P.deltaLow / p) / 10)
    (hε₂ : ε₀ ≤ sc.Xs * (⨅ i, P.b i) / (4 * S.maxWeight))
    (hZa : (P.Z0 : ℝ) ≤ pr.Za) (hZa' : (pr.Za : ℝ) < P.Z0 + ε₀) (hB : pr.ConditionBPrime) :
    ∃ (c : MvPowerSeries (Fin (n + 1)) S.k) (hc : constantCoeff c = 0),
      S.Dominates (P.centreV (P.Z0 - ε₀).toNNReal c hc) :=
  propositionZ_main hG hw P heta sc pr ε₀ hZ hε hε₁ hε₂ hZa hZa' hB

end LimitLemma

end LargeCharacteristic

end
