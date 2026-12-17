import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.TowerPoints
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics

theorem extension_tower_property {p : ℕ} [Fact p.Prime] : towerOfExtensions.{u} p := by
  intro j P _ _ _ hP r w hw
  have : CompleteSpace P := Desingularization.SemistableReduction.RegularModels.GeometricFields.SphericallyComplete.completeSpace_of_sphericallyComplete hP.sph
  have htp := tensorProduct_of_tower hw
  refine ⟨isQuotient_of_tensorProduct htp, fun g hg => isIso_of_tensorProduct htp g hg, fun r' w' hw' => tower_comp hw hw', ?_⟩
  intro Q _ _ _ i hi
  have hwQ := tower_map hi hw
  refine ⟨hwQ, fun z => points_le hwQ z, fun _ z hz => ?_⟩
  have : CharP Q p := charP_of_injective_ringHom i.injective p
  exact points_eq hwQ z hz

end Desingularization.SemistableReduction.RegularModels.HullDynamics
