import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CorrespondenceChartDistanceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.SupremumUntiltNormOnBall
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltNormOnChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistUltrametricSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.SupremumUntiltNormOnBallSupplement
section
open NNReal
universe u

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)

section
variable {n : ℕ} {S : Type u} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupNormOnBall.hasSameCenter_chartDist_le_iff (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistUltrametric V n S) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S}
    {a b : S →+* WittVector p O} {τa τb : Fin n → O}
    (ha : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C a τa) (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C b τb) (hab : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V a b) {r : ℝ≥0}
    (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C a b ≤ r)
    (hr : r < 1) {c : S →+* WittVector p O} {τc : Fin n → O} (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C c τc) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V b c ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C b c ≤ r) ↔ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V a c ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C a c ≤ r) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.hasSameCenter_trans V hab h1, ?_⟩
    have ht := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.chartDist_le_max_of_lt_one V hU hAC ha hb hc hab h1 (hd.trans_lt hr) (h2.trans_lt hr)
    exact ht.trans (max_le hd h2)
  · rintro ⟨h1, h2⟩
    have hba := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.hasSameCenter_symm V hab
    have hs := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.chartDist_comm_of_lt_one V hU hAC ha hb hab (hd.trans_lt hr)
    refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.hasSameCenter_trans V hba h1, ?_⟩
    have ht := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.chartDist_le_max_of_lt_one V hU hAC hb ha hc hba h1 (hs.trans_lt (hd.trans_lt hr))
      (h2.trans_lt hr)
    exact ht.trans (max_le (hs.trans_le hd) h2)

end

end

end Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.SupremumUntiltNormOnBallSupplement
