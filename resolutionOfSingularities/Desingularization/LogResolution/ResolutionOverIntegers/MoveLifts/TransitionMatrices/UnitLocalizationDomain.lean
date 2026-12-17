import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ReductionToTorsorRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Mathlib.RingTheory.Etale.Basic
import Mathlib.Algebra.DualNumber
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

namespace UniversalReductionRing

open MvPolynomial Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas

universe w

variable {p : ℕ} [Fact p.Prime] {S : Type w} [CommRing S]

theorem charP_modP [IsDomain (modP p S)] : CharP (modP p S) p :=
  (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : S)}))]
    exact Ideal.Quotient.mk_singleton_self _)

end UniversalReductionRing

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
