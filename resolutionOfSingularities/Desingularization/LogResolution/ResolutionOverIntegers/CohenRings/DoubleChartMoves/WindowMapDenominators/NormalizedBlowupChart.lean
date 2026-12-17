import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.MonomialNormPreserved
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.NormalizedBlowupDenominator
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.IntegrallyClosedAdjoin
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.IntegrallyClosedLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.BoundaryDenominatorFractions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.GradedChartsAtPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.GradedChartCovers
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.BallPointChartHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal

universe u

namespace UntiltNorm
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators 

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm.le_normalizedBlowupChart (baseSubalgebra : Subalgebra k L) {r : ℕ} (f : Fin (r + 1) → L) : baseSubalgebra ≤ Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.normalizedBlowupChart baseSubalgebra f :=
  fun _ hy => IntegralClosureLocalization.le_normalization _ (Algebra.subset_adjoin (Or.inl hy))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm.exists_mul_pow_mem_of_mem_normalizedBlowupChart {baseSubalgebra : Subalgebra k L} (hA0 : Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.IsIntegrallyClosedIn k baseSubalgebra) {r : ℕ} (f : Fin (r + 1) → L) (hf : ∀ i, f i ∈ baseSubalgebra)
    (hf0 : f 0 ≠ 0) {x : L} (hx : x ∈ Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.normalizedBlowupChart baseSubalgebra f) : ∃ m : ℕ, x * f 0 ^ m ∈ baseSubalgebra := by
  set A := Algebra.adjoin k ((baseSubalgebra : Set L) ∪ Set.range fun i => f i / f 0) with hAdef
  have hTA : baseSubalgebra ≤ A := fun y hy => Algebra.subset_adjoin (Or.inl hy)
  have hAS : A ≤ AwaySubalgebra.awaySubalgebra baseSubalgebra (f 0) (hf 0) := by
    refine Algebra.adjoin_le ?_
    rintro y (hy | ⟨i, rfl⟩)
    · exact ⟨0, by simpa using hy⟩
    · refine ⟨1, ?_⟩
      rw [pow_one, div_mul_cancel₀ _ hf0]
      exact hf i
  have hint : IsIntegral A x := IntegralClosureLocalization.mem_normalization_iff.1 hx
  exact AwaySubalgebra.mem_awaySubalgebra_of_isIntegral (hf 0) hA0 hTA hAS hint

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {p : ℕ} [Fact p.Prime] {mt : ℕ} {tt : Fin mt → k} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p tt} {l : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltNorm.isIntegrallyClosedIn_baseChartAdjoinVariables (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (cB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p F₀.π F₀.X) : Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.IsIntegrallyClosedIn k (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' cB) := by
  have hset : ((mapToExtensionField (K' := K') cB.A : Subalgebra k K') : Set K') = algebraMap K K' '' (cB.A : Set K) := by
    ext y; simp [mapToExtensionField]
  have h := integrallyClosedAdjoinIndependent k K K' cB.A X'.v X'.indep X'.gen cB.chart.2.2
  rw [hset] at h
  exact h

end

end UntiltNorm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
