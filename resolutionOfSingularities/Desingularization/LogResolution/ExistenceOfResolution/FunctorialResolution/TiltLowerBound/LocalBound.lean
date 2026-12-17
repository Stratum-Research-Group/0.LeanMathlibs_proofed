import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.BoundednessConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.GlobalBound
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.LocalCondition
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.LocalBound
universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.tilt_ideal_bounds_untilt_norm_of_local {p : ℕ} [Fact p.Prime] (hloc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.TiltIdealBoundsUntiltNormLocally.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.TiltIdealBoundsUntiltNorm.{u} p := by
  intro s X J D hJ hat χ L γ hχ O _ _ _ Vp hAC hF1 j τb hj hc
  obtain ⟨a, hge, hle⟩ := hloc s X J D hJ hat χ L γ hχ O Vp hAC hF1 j τb hj hc
  obtain ⟨g, hg, hgv⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.tilt_bounded_global X J D hJ χ L γ hχ O Vp hAC hF1 j τb hc a hle
  refine ⟨g, hg, ?_⟩
  rw [hgv]
  exact hge

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.LocalBound
