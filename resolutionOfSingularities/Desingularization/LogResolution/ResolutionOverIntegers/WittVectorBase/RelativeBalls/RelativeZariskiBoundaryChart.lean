import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RelativeLogChart
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.UnitBalls

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent

universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

structure RelativeZariskiBoundaryChart (p : ℕ) (π : IdealSheaf k K) (U : PointSpace k K) where
  n : ℕ
  S : Type u
  [instCommRingChartRing : CommRing S]
  C : RelativeLogChart k n S
  A : Subalgebra k K
  chart : IsNormalAffineChart A
  sub : spec A ⊆ U
  σ : S →+* A
  surj : Function.Surjective σ
  ker : RingHom.ker σ = Ideal.span {C.equation p}
  pi : ∀ R ∈ spec A, π R = spanIn R {((σ (∏ i, C.coord i ^ C.α i) : A) : K)}
  base : σ.comp C.structureMap = algebraMap k A

attribute [instance] RelativeZariskiBoundaryChart.instCommRingChartRing

end

end Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.UnitBalls
