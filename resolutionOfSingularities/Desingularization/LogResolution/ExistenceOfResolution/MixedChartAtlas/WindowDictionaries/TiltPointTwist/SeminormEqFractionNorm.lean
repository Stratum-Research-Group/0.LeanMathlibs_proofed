import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.TiltPointTwist.FractionNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.TiltPointTwist.SeminormEqFractionNorm
section

universe u

section

section
variable {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}
variable (τ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint Vp kb Kb)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.TiltPointTwist.seminorm_eq_fractionNorm {x : Kb} (hx : x ∈ τ.R) : τ.seminorm x = (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.fractionFieldNorm Vp (τ.η ⟨x, hx⟩) : ℝ) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint.seminorm, dif_pos hx]

end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.TiltPointTwist.SeminormEqFractionNorm
