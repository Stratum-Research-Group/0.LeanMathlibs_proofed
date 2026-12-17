import Desingularization.SemistableReduction.SncBlowups.ModelPresentations
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ModelDomination
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma hasCenter_of_dominates {w : Desingularization.LogRegularModels.SeminormPoint k K} {R R' : Subalgebra k K} (hc : w.HasCenter R) (hd : Desingularization.LogRegularModels.Dominates R R') : w.HasCenter R' := by
  refine ⟨hd.1.trans hc.1, fun f hf => ⟨(hc.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hc.2 f (hd.1 hf)).2]
  constructor
  · intro hn hu
    exact hn ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro hn
    exact (hd.2 ⟨hf, hn⟩).2

lemma isInvariantUnderUnitPolydisc_of_gaussNorm_eq (hWeightedBoundProperties : CubeTranslations.WeightedBoundProperties k) {σ : Type} {η : Desingularization.LogRegularModels.SeminormPoint k K} {ξ : Subalgebra k K} (τ : SeriesAlgHom k K σ) (hmove : IsDeformation τ)
    (hloc : IsLocalizationOf ξ η.R) (hcen : η.HasCenter ξ) (hkeep : PreservesCoeffs τ ξ)
    (hg : ∀ f ∈ ξ, Desingularization.SemistableReduction.BallPresentations.gaussNorm η (τ f) = η.v f) : CubeTranslations.IsInvariantUnderUnitPolydisc η τ :=
  hWeightedBoundProperties.frac τ (fun _ => zero_le_one) hmove hloc fun f hf => by
    have h1 : CubeTranslations.IsBoundedOnPolydisc η (fun _ => 1) (τ f) 1 :=
      hWeightedBoundProperties.keeps hcen (fun _ => ⟨zero_le_one, le_rfl⟩) (hkeep f hf)
    exact (hWeightedBoundProperties.gauss_iff h1).1 (hg f hf).le

end
end Desingularization.SemistableReduction.SingularLocusIdeals.ModelDomination
