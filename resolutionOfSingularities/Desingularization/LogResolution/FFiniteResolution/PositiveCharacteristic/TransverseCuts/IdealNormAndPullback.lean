import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ChartDomination
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ChartsNearGaussPointWithSupport
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem le_idealNorm {W : BirationalSpace k K} {J : IdealSheaf k K} {w : SeminormPoint k K} {R : Subalgebra k K} (hR : R ∈ W) (hc : w.HasCenterOn R)
    (hJ : ∀ R' ∈ W, J R' ⊆ R') {f : K} (hf : f ∈ J R) : w.v f ≤ idealNorm W J w := by
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro t ⟨R', hR', hc', f', hf', rfl⟩
    exact (hc'.2 f' (hJ R' hR' hf')).1
  · exact ⟨R, hR, hc, f, hf, rfl⟩

theorem idealNorm_le {W : BirationalSpace k K} {J : IdealSheaf k K} {w : SeminormPoint k K} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ R ∈ W, w.HasCenterOn R → ∀ f ∈ J R, w.v f ≤ t) : idealNorm W J w ≤ t := by
  apply Real.sSup_le _ ht
  rintro s ⟨R, hR, hc, f, hf, rfl⟩
  exact h R hR hc f hf

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ChartsNearGaussPointWithSupport
