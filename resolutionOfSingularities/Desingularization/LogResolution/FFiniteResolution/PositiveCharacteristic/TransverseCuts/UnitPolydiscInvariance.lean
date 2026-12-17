import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.FamiliesAtPoint
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ModelsAtPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma hasCenter_of_dominates {w : SeminormPoint k K} {R R' : Subalgebra k K} (hc : w.HasCenterOn R) (hd : Dominates R R') : w.HasCenterOn R' := by
  refine ⟨hd.1.trans hc.1, fun f hf => ⟨(hc.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hc.2 f (hd.1 hf)).2]
  constructor
  · intro hn hu
    exact hn ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro hn
    exact (hd.2 ⟨hf, hn⟩).2

lemma isInvariantUnderUnitPolydisc_of_gaussNorm_eq (hGaussBoundRules : LocalCubeCharts.GaussBoundRules k) {σ : Type} {η : SeminormPoint k K} {ξ : Subalgebra k K} (τ : PowerSeriesHom k K σ) (hmove : IsConstantCoeffSection τ)
    (hloc : IsLocalizationOf ξ η.R) (hcen : η.HasCenterOn ξ) (hkeep : Preserves τ ξ)
    (hg : ∀ f ∈ ξ, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm η (τ f) = η.v f) : LocalCubeCharts.IsInvariantUnderUnitPolydisc η τ :=
  hGaussBoundRules.frac τ (fun _ => zero_le_one) hmove hloc fun f hf => by
    have h1 : LocalCubeCharts.IsBoundedOnPolydisc η (fun _ => 1) (τ f) 1 :=
      hGaussBoundRules.keeps hcen (fun _ => ⟨zero_le_one, le_rfl⟩) (hkeep f hf)
    exact (hGaussBoundRules.gauss_iff h1).1 (hg f hf).le

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ModelsAtPoints
