import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.PowerSeriesCoefficientSubalgebra
open scoped BigOperators
open MvPowerSeries Polynomial
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.MoveAlgebraicity
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
universe u

section
variable {k A : Type u} [Field k] [CommRing A] [IsDomain A] [Algebra k A] (B : Subalgebra k A)

theorem algebraMap_fractionRing_injective : Function.Injective (algebraMap B (FractionRing A)) := by
  have : (algebraMap B (FractionRing A)) = (algebraMap A (FractionRing A)).comp (algebraMap B A) := by
    ext b; exact IsScalarTower.algebraMap_apply B A (FractionRing A) b
  rw [this]; exact (IsFractionRing.injective A (FractionRing A)).comp Subtype.val_injective

instance instFaithfulSMulFractionRing : FaithfulSMul B (FractionRing A) :=
  (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap_fractionRing_injective B)

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

instance instIsDomainMvPowerSeries : IsDomain (MvPowerSeries σ K) := NoZeroDivisors.to_isDomain _

end

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.MoveAlgebraicity
