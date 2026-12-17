import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.StandardPointConstruction
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.UntiltPointOfLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogBlowupProperties
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.BallChartData
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SeparatedSpace
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TubeSupremum
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesDistinguishedLocal
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.UntiltPointOfRingHom.UntiltPointOfRingHom
section

open NNReal

universe u

section

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) [Algebra k (WittVector p O)]
variable (A : Subalgebra k K) (ξ : WittVector p O) (θ : A →ₐ[k] _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ)

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.UntiltPointOfRingHom.kernelIdeal : Ideal A := RingHom.ker (θ : A →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ)

variable [IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ)]

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.UntiltPointOfRingHom.instIsPrimeKernelIdeal : (_root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.UntiltPointOfRingHom.kernelIdeal Vp A ξ θ).IsPrime := RingHom.ker_isPrime _

end

end

end

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.UntiltPointOfRingHom.UntiltPointOfRingHom
