import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.LocalModelRadicals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ModelAtPoint
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

lemma hasCenter_of_dominates {w : SeminormPoint vk K} {R R' : Subalgebra vk.integer K} (hc : w.HasCenter R) (hd : Dominates R R') : w.HasCenter R' := by
  refine ⟨hd.1.trans hc.1, fun f hf => ⟨(hc.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hc.2 f (hd.1 hf)).2]
  constructor
  · intro hn hu
    exact hn ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro hn
    exact (hd.2 ⟨hf, hn⟩).2

lemma fixes_of_gaussNorm_eq (hWeightedBound : CoordinateShiftsOnBalls.WeightedBoundProperties vk) {σ : Type} {η : SeminormPoint vk K} {ξ : Subalgebra vk.integer K} (τ : PowerSeriesHom vk K σ) (hmove : IsDeformationMap τ)
    (hloc : IsLocalizationOf ξ η.R) (hcen : η.HasCenter ξ) (hkeep : MapsCoeffsInto τ ξ)
    (hg : ∀ f ∈ ξ, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η (τ f) = η.v f) : CoordinateShiftsOnBalls.IsInvariantUnderUnitPolydisc η τ :=
  hWeightedBound.frac τ (fun _ => zero_le_one) hmove hloc fun f hf => by
    have h1 : CoordinateShiftsOnBalls.IsBoundedOnPolydisc η (fun _ => 1) (τ f) 1 :=
      hWeightedBound.keeps hcen (fun _ => ⟨zero_le_one, le_rfl⟩) (hkeep f hf)
    exact (hWeightedBound.gauss_iff h1).1 (hg f hf).le

end
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ModelAtPoint
