import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.FiberExtensionLift
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics

theorem exists_extension_of_fiber {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hFZ : FiniteZeros.{u}) : fiberExtension k p := by
  intro j P _ _ _ G β hH
  refine ⟨fun Q _ _ _ i hi => ?_, fun ρ hρ => ?_, fun H _ _ _ T₁ T₂ d hd hPt hne => ?_,
    fun ρ Δ hρ hΔ => ?_⟩
  · exact FiberExtension.fiber_map hFZ hH.big (fun m => FiberExtension.hasBoundedCoeffs_integers G (β m)) hH.jc Q i hi
  · exact FiberExtension.fiber_finite hFZ hH.big (fun m => FiberExtension.hasBoundedCoeffs_integers G (β m)) hH.jc hρ
  · exact FiberExtension.fiber_eq_image_of_isAutomorphism hFZ G β hH H T₁ T₂ d hd hPt hne
  · exact FiberExtension.exists_fiber_extension_lift hFZ G β hH ρ Δ hρ hΔ

end Desingularization.SemistableReduction.RegularModels.HullDynamics
