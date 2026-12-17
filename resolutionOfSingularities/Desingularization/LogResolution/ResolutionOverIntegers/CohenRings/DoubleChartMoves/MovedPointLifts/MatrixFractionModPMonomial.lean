import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.ChartRefinement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverse
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.existsMatrixFractionModPMonomial (k : Type u) [CommRing k] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.ExistsMatrixFractionModPMonomial k := by
  intro K _ _ p _ π U c₁ c'' ι fA fS RB _ hu hf hloc a b Y
  classical
  choose s n hs using fun z : Fin a × Fin b => hloc (Y z.1 z.2)
  let N := Finset.univ.sup n
  have hn : ∀ z, n z ≤ N := fun z => Finset.le_sup (Finset.mem_univ z)
  refine ⟨fS * fS ^ N, fun i l => s (i, l) * fS ^ (N + 1 - n (i, l)), fS ^ N, fA ^ N, rfl,
    by rw [map_pow, map_pow, hf], by rw [SubmonoidClass.coe_pow]; exact Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isUnitIn_pow hu N,
    fun i l => ?_⟩
  have e : ι (s (i, l) * fS ^ (N + 1 - n (i, l))) - ι (fS * fS ^ N) * Y i l =
      -(ι fS ^ (N + 1 - n (i, l))) * (ι fS ^ n (i, l) * Y i l - ι (s (i, l))) := by
    have e1 : ι (fS * fS ^ N) = ι fS ^ (N + 1 - n (i, l)) * ι fS ^ n (i, l) := by
      rw [← pow_add, Nat.sub_add_cancel (by have := hn (i, l); omega), map_mul, map_pow, pow_succ']
    rw [e1, map_mul, map_pow]; ring
  rw [e]
  exact Ideal.mul_mem_left _ _ (hs (i, l))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
