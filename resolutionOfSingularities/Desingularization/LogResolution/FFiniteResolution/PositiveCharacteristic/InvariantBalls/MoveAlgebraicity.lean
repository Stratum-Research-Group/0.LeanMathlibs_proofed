import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.PowerSeriesCoefficientSubalgebra
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem moveAlgebraicity_of_subalgebraSpecProperties (_hB : SubalgebraSpecProperties k) : MoveAlgebraicity k where
  car := by
    intro K _ _ σ τ R S _ _ _ hC
    exact hC.2.2.2
  car_mono := by
    intro K _ _ σ τ R R' S hD hC
    exact MoveAlgebraicity.isCarriedBy_of_dominates τ hD hC
  car_ext := by
    intro K _ _ K' _ _ σ ι i v τ τ' R S R' hE hgen hR' hD hv hC
    exact MoveAlgebraicity.isCarriedBy_adjoin_of_isExtensionFixing i v τ τ' hR' hE hgen hD hv hC
  ofAlg := by
    intro K _ _ p A R _ hp hR hT hsep
    obtain ⟨P, -, rfl⟩ := hR
    exact ⟨A, le_rfl, fun x hx => Algebra.subset_adjoin (Or.inl hx), hp.2.1,
      ⟨p.T, hp.1, hT, hp.2.2.1, hp.2.2.2⟩, hsep⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
