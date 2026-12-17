import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.FiberProjection
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.FiberReducedness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.OffParameterZero
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.RootTorsorAndLift
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.FiberConditions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorRegular_of_regularOnParamZero (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.RootTorsorRegularOnParamZero.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.RootTorsorRegular.{u} p := fun E r0 h1 =>
  ⟨fun x => by
    by_cases hx : x ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorScheme p E r0).zeroLocus (U := ⊤) {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootParam p E r0}
    · exact (h E r0 h1 x hx).1
    · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.isRegularLocalRing_off_param_zero E r0 x hx,
   fun x hx => (h E r0 h1 x hx).2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorFiberConditions_of (hRed : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.RootTorsorFiberReduced.{u} p) (hTor : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.RootParamNonZeroDivisorOnFiber.{u} p) (hPure : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.RootTorsorFiberPureDimensional.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.RootTorsorFiberConditions.{u} p :=
  fun E r0 h1 => ⟨hRed E r0 h1, hTor E r0 h1, hPure E r0 h1, fun z hz => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.isRegularLocalRing_fiber_stalk_off_param_zero E r0 h1 z hz⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.exists_root_torsor_and_lift (hReg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.RootTorsorRegularOnParamZero.{u} p) (hPure : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.RootTorsorFiberPureDimensional.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsRootTorsorAndLift.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.exists_root_torsor_and_lift_of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorRegular_of_regularOnParamZero hReg) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorFiberConditions_of _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.root_torsor_fiber_reduced _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.root_param_nonZeroDivisor_on_fiber hPure)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.FiberConditions
