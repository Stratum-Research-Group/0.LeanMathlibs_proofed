import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.BallChartData
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.BallChartDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.BallParametrization
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Mathlib.RingTheory.MvPowerSeries.Substitution
namespace Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.BallParametrizationSupplement
section

universe u

section

variable {R : Type*} [CommRing R]

end

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.rescaleEmbedding_distinguishedPowerSeries (nB l : ℕ) (c π₀ : O) (h : MvPowerSeries (Fin nB) (WittVector p O)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.RescaledSubstitution.rescaleEmbedding nB l (WittVector.teichmuller p c) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.RescaledSubstitution.rescaleEmbedding nB l (WittVector.teichmuller p c) h) := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries, map_sub, map_mul, AlgHom.commutes]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.existsBallParametrization (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (nB l : ℕ) (SB : Type u) [CommRing SB] : _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.ExistsBallParametrization Vp nB l SB := by
  intro CB jB τB ρ hL _hD
  obtain ⟨⟨J, hJ⟩, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsUniquePowerSeriesExtension (p := p) (O := O) nB SB CB jB
  obtain ⟨h₀, hh₀⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationEqDistinguishedPowerSeries Vp nB SB CB jB τB J hL hJ
  refine ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.RescaledSubstitution.rescaleEmbedding nB l (WittVector.teichmuller p ρ)).toRingHom.comp J,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.RescaledSubstitution.rescaleEmbedding nB l (WittVector.teichmuller p ρ) h₀, ?_, ?_, ?_⟩
  · show _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.RescaledSubstitution.rescaleEmbedding nB l _ (J (CB.equation p)) = _
    rw [hh₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.rescaleEmbedding_distinguishedPowerSeries]
  · intro s
    show MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.RescaledSubstitution.rescaleEmbedding nB l _ (J s)) = _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.RescaledSubstitution.constantCoeff_rescaleEmbedding, hJ.1]
  · intro i
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.RescaledSubstitution.rescaleEmbedding nB l _ (J (CB.coord i)) = _
    rw [hJ.2 i]
    simp only [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, map_add,
      map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.RescaledSubstitution.rescaleEmbedding_C, _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.RescaledSubstitution.rescaleEmbedding_X, map_mul]
    ring

end

end Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.BallParametrizationSupplement
