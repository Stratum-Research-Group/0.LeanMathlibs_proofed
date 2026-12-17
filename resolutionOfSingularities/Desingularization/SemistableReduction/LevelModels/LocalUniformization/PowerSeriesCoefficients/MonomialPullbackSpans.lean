import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PresentationFamilyExistence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainLiftsToEquivariant
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

lemma span_subset_of_subset {R : Subalgebra vk.integer K} {S : Set K} (h : S ⊆ R) : span R S ⊆ R :=
  (span_subset_radical (subset_radical h)).trans radical_subset

lemma pullback_eq_span_of_dominates (hI : IdealSheafProperties vk) (hM : ModelProperties vk) {j} {F : EquivariantVarietyWithBoundary vk K j} {W V : ModelSpace vk K} (hW : F.IsAdmissibleBlowup W)
    (hVW : IsOpenSubspace V W) (hVv : IsSeparatedVariety V) {R R₀ : Subalgebra vk.integer K} (hR₀ : R₀ ∈ V) (hR : IsLocalSubalgebra R)
    (hd : Dominates R R₀) : pullback F.X F.π R = span R (pullback F.X F.π R₀) := by
  have hov : IsOver V F.X := fun R' hR' => (hM.var hW).2.2.1.1 R' (hVW.1 hR')
  rw [← hI.pull_pull F.var hVv hov hR ⟨R₀, hR₀, hd⟩]
  exact hI.pull_at hVv hR₀ hR hd

lemma pullback_subset_of_mem (hI : IdealSheafProperties vk) (hM : ModelProperties vk) (hV : VarietyProperties vk) {j} {F : EquivariantVarietyWithBoundary vk K j} {W V : ModelSpace vk K} (hW : F.IsAdmissibleBlowup W)
    (hVW : IsOpenSubspace V W) {R₀ : Subalgebra vk.integer K} (hR₀ : R₀ ∈ V) : pullback F.X F.π R₀ ⊆ R₀ := by
  have hWv := (hM.var hW).1
  have hWo : IsOpenSubspace W W := ⟨subset_rfl, fun R hR => hV.pt hWv hR⟩
  exact (hI.at_pt hWo (hM.var hW).2.2.2.1.1 (hVW.1 hR₀)).1

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainLiftsToEquivariant
