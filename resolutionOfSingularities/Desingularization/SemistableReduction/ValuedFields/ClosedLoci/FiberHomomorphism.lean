import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.GenericFiber
universe u

namespace Desingularization.SemistableReduction.RegularModels.HullDynamics

theorem exists_fiber_hom {k : Type u} [Field k] {p : ℕ} (hV : fiberVolume k p) (hL : Desingularization.SemistableReduction.RegularModels.GeometricFields.DenseOrbitProperty.{u}) :
    fiberHom k :=
  FiberHomeomorphism.exists_homeomorph_fiber hV hL

theorem exists_fiber_extension {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (hV : fiberVolume k p)
    (hL : Desingularization.SemistableReduction.RegularModels.GeometricFields.DenseOrbitProperty.{u}) : genericFiber k p :=
  FiberHomeomorphism.exists_generic_fiber hV hL

end Desingularization.SemistableReduction.RegularModels.HullDynamics
