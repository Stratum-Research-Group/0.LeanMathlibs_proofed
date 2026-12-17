import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.BaseMovesAndIdentityPrinciple
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.DvrPoints
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ChartGluing.MonomialQuotientCongrDefs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.NaturalLift
import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.IdentityPrincipleOfDvrPoint
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ChartGluing.MonomialQuotientCongr
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal

universe u w

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.identityPrincipleOnDVRLikePoints {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple.IdentityPrincipleOnDVRLikePoints.{u, w} V κ := by
  intro hS C _ _ _ _ ι _ x α hx hf0 c h
  have : IsNoetherianRing C := Algebra.EssFiniteType.isNoetherianRing κ C
  rw [Ideal.mem_span_singleton]
  refine Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.PrimeMultiplicity.prod_pow_dvd_of_emultiplicity_le x α hx Finset.univ _ fun i _ hpi hαi => ?_
  have : (Ideal.span {x i}).IsPrime := (Ideal.span_singleton_prime hpi.ne_zero).mpr hpi
  have hfq : (∏ j, x j ^ α j) ∈ Ideal.span {x i} := Ideal.mem_span_singleton.mpr
    (dvd_trans (dvd_pow_self _ hαi.ne') (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
  obtain ⟨φ, hφ0, hφ1, hiff⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.existsPointOfDvrLocalization.{u, w} V κ hS C (Ideal.span {x i})
    (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.PrimeMultiplicity.isDiscreteValuationRing_localization_span_prime hpi) _ hfq
    (mem_nonZeroDivisors_of_ne_zero hf0)
  apply Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.PrimeMultiplicity.emultiplicity_le_of_mem_span_localization hpi
  rw [hiff]
  exact h φ hφ0 hφ1 (Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates.PrimePowerValues.valueEqOneOrPowLe_prod_pow_of_prime x α hx i hpi hfq V φ hφ0 hiff)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
