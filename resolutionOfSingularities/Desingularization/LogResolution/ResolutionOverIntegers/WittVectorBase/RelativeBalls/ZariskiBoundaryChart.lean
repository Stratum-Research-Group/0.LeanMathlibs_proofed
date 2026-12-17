import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.PowerSeriesExtension.LogChart
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.UnitBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart hiding LogChart IsPointLift IsPowerSeriesExtension chartDist
open Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.ChartLifts
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

structure ZariskiBoundaryChart (p : ℕ) (π : IdealSheaf k K) (U : PointSpace k K) where
  n : ℕ
  S : Type u
  [instCommRingChartRing : CommRing S]
  C : Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.ChartLifts.LogChart n S
  A : Subalgebra k K
  chart : IsNormalAffineChart A
  sub : spec A ⊆ U
  σ : S →+* A
  surj : Function.Surjective σ
  ker : RingHom.ker σ = Ideal.span {C.definingElement p}
  pi : ∀ R ∈ spec A, π R = spanIn R {((σ (∏ i, C.coord i ^ C.α i) : A) : K)}
  red : C.Λ →+* k
  red_surj : Function.Surjective red
  base : σ.comp C.baseMap = (algebraMap k A).comp red

attribute [instance] ZariskiBoundaryChart.instCommRingChartRing

end

end Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.UnitBalls
