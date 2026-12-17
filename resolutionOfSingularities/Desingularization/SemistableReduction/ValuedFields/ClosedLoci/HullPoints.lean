import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.HullPointsOverCenter
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics

theorem exists_points_in_hull {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hL : Desingularization.SemistableReduction.RegularModels.GeometricFields.DenseOrbitProperty.{u}) (hvol : fiberVolume k p) : hullPoints k := by
  intro L P _ _ _ _ _ m B y η Ψ hBig hR hF H
  haveI : CompleteSpace P := completeSpace_of_sphericallyComplete hBig.sph
  refine ⟨hull_fiber H hF, fun r c h => hull_supNorm H c h, fun b hb => ?_, fun g hg hfix => ?_,
    fun Q _ _ _ i hi Ψ' hΨ' => hull_base H Q i hi Ψ' hΨ'⟩
  · obtain ⟨g, hg, hgη⟩ := exists_isometry hL hBig hF H hb
    obtain ⟨hfib, hgh⟩ := exists_mem_hull_of_fiber hvol hBig hR hF H hb g hg hgη
    exact ⟨g, shiftHom H.ex H.restr b hb, hgh, hgη, fun h => rfl, hfib⟩
  · constructor
    · rintro ⟨b, hb, hgη⟩
      exact (exists_mem_hull_of_fiber hvol hBig hR hF H hb g hg hgη).2
    · intro hgh
      exact exists_mem_hull_of_center H hF hgh

end Desingularization.SemistableReduction.RegularModels.HullDynamics
