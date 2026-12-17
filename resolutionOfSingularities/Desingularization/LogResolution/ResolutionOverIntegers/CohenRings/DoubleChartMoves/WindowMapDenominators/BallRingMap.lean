import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FormalExpansionMap
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.BallParametrization
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.RescaledSubstitution end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.RescaledSubstitution

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

universe u

namespace RescaledSubstitution
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.RescaledSubstitution

end RescaledSubstitution

open Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.RescaledSubstitution

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.rescaleEmbedding_distinguishedPowerSeries (nB l : ℕ) (c π₀ : O) (h : MvPowerSeries (Fin nB) (WittVector p O)) :
    rescaleEmbedding nB l (WittVector.teichmuller p c) (distinguishedPowerSeries π₀ h) =
      distinguishedPowerSeries π₀ (rescaleEmbedding nB l (WittVector.teichmuller p c) h) := by
  simp only [distinguishedPowerSeries, map_sub, map_mul, AlgHom.commutes]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.existsBallRingMap (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : PerfectCompleteValuation p O) (nB l : ℕ) (SB : Type u) [CommRing SB] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ExistsBallRingMap Vp nB l SB := by
  intro CB jB τB ρ hL _hD
  obtain ⟨⟨J, hJ⟩, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := p) (O := O) nB SB CB jB
  obtain ⟨h₀, hh₀⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.formalExpansionEquationIsDistinguishedSeries Vp nB SB CB jB τB J hL hJ
  refine ⟨(rescaleEmbedding nB l (WittVector.teichmuller p ρ)).toRingHom.comp J,
    rescaleEmbedding nB l (WittVector.teichmuller p ρ) h₀, ?_, ?_, ?_⟩
  · show rescaleEmbedding nB l _ (J (CB.definingEquation p)) = _
    rw [hh₀, rescaleEmbedding_distinguishedPowerSeries]
  · intro s
    show MvPowerSeries.constantCoeff (rescaleEmbedding nB l _ (J s)) = _
    rw [constantCoeff_rescaleEmbedding, hJ.1]
  · intro i
    show rescaleEmbedding nB l _ (J (CB.coord i)) = _
    rw [hJ.2 i]
    simp only [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, map_add, map_mul,
      rescaleEmbedding_C, rescaleEmbedding_X, map_mul]
    ring

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
