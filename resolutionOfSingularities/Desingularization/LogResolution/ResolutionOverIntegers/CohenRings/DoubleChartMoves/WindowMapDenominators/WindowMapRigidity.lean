import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.MonomialBaseRigidity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.WindowOfLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.NearnessOfWindowReading
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.FractionWithBoundaryDenominator
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.MoveNormalFormConditions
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

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal

universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.windowMapOfWindowDataAndReading : WindowMapOfWindowDataAndReading Λ p κ red s t φ := by
  intro hPrep hKap hRead hB K K' _ _ _ _ _ _ _ _ F₀ N l X' V O _ _ _ Vp hStd hDEN R D hIsMonomialBaseLift j₁ τ₁ hL₁ hD₁
  obtain ⟨W⟩ := hPrep hB K K' F₀ N X' V O Vp hStd hDEN R D hIsMonomialBaseLift j₁ τ₁ hL₁ hD₁
  obtain ⟨κw, hκFF, hκc, hκt, hκs⟩ := hKap K K' F₀ N X' V O Vp R D j₁ τ₁ W hL₁ hD₁
  refine ⟨D.cB.n + l, Ideal.span {distinguishedPowerSeries (∏ i, W.τB i ^ D.cB.C.α i) W.h}, κw, hκFF, hκc, hκt, ?_⟩
  intro j₂ τ₂ hL₂ hD₂ hSim
  exact DistinguishedPowerSeries.exists_isBallPt_sub_map_mem_span_of_isSimilar D Vp j₁ τ₁ W κw hκFF hκs (hRead O Vp D.cB.n l D.cB.S) hStd.2.1 hStd.1 j₂ τ₂ hL₂ hD₂ hSim

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.isRigidAtChartsOfDenominators_of_existsWindowMap (hW : ExistsWindowMapOfMonomialBase Λ p κ red s t φ) (hF : IsNearOfWindowReading.{u}) : IsRigidAtChartsOfDenominatorsOfMonomialBase Λ p κ red s t φ := by
  intro hB K K' _ _ _ _ _ _ _ _ F₀ N l X' V O _ _ _ Vp hStd hDEN R D hIsMonomialBaseLift _hAC j₁ j₂ τ₁ τ₂ hL₁ hL₂ hD₁ hD₂ hSim
  obtain ⟨m', I, κw, _hFF, hc, ht, hread⟩ := hW hB K K' F₀ N X' V O Vp hStd hDEN R D hIsMonomialBaseLift j₁ τ₁ hL₁ hD₁
  obtain ⟨ε, ψ, hψ, hrad, hj⟩ := hread j₂ τ₂ hL₂ hD₂ hSim
  exact hF p O Vp D.c.n D.c.S D.c.C j₁ j₂ τ₁ τ₂ m' I κw ε ψ hL₁ hL₂ hD₁ hD₂ hc ht hψ hrad hj

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.isRigidOnNaturalChartsOfMonomialBaseOfRigidAt : IsRigidOnNaturalChartsOfMonomialBaseOfRigidAt Λ p κ red s t φ := by
  intro hB K K' _ _ _ _ _ _ _ _ F₀ N l X' V O _ _ _ Vp hStd hDEN hR5 R D hIsMonomialBaseLift
  exact hR5 hB K K' F₀ N X' V O Vp hStd hDEN R D.toGradedChartAtPoint hIsMonomialBaseLift

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.isRigidOnNaturalChartsOfMonomialBase_of_existsWindowMap (hW : ExistsWindowMapOfMonomialBase Λ p κ red s t φ) (hB : FrobeniusLiftBase Λ p κ red s t φ) :
    ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
      [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K')
      (V : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace Λ K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O),
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.StandardPointConstructionHyp Λ p κ K K' F₀ N X' V O Vp → IsRigidOnNaturalChartsOfMonomialBase p F₀ N X' V Vp := by
  intro K K' _ _ _ _ _ _ _ _ F₀ N l X' V O _ _ _ Vp hStd
  exact isRigidOnNaturalChartsOfMonomialBaseOfRigidAt Λ p κ red s t φ hB K K' F₀ N X' V O Vp hStd (existsFractionWithBoundaryDenominator Λ p κ red s t φ)
    (isRigidAtChartsOfDenominators_of_existsWindowMap Λ p κ red s t φ hW isNearOfWindowReading)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
