import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.CompleteValuedGrounds.TrivialTorusGrading
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PowerSeriesFlatten
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.FramesAndCubes
noncomputable section
open scoped NNReal BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.LevelSubrings.LaurentSeriesValuedField
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0} [DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

theorem trivialLocalPresentation_expansion (hL : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀) (f : K) : (trivialLocalPresentation hL).τ f = C f := by
  change algebraMap K (MvPowerSeries (Fin 0) K) f = C f
  rw [MvPowerSeries.algebraMap_apply]; rfl

theorem isTorusPresentation_trivialLocalPresentation (G : TorusGrading vk K 0) (hL : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀) : IsTorusPresentation G (trivialLocalPresentation hL) :=
  ⟨rfl, fun _ => rfl, rfl, fun l f _ => by rw [trivialLocalPresentation_expansion]; congr 1⟩

theorem coeff_trivialLocalPresentation_expansion_mem (hL : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀) (K₀ : Subfield K) (f : K) (hf : f ∈ K₀) (d) :
    coeff d ((trivialLocalPresentation hL).τ f) ∈ K₀ := by
  classical
  rw [trivialLocalPresentation_expansion, MvPowerSeries.coeff_C]
  split_ifs
  · exact hf
  · exact K₀.zero_mem

def trivialPresentationChain (F : EquivariantVarietyWithBoundary vk K 0) (hL : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀) : PresentationChain F F.X where
  tor := trivialLocalPresentation hL
  isTor := isTorusPresentation_trivialLocalPresentation F.G hL
  M := []
  πst := fun m hm => by simp at hm
  rad := fun m hm => by simp at hm
  commT := fun m hm => by simp at hm
  comm := List.Pairwise.nil
  unit := fun m hm => by simp at hm
  lev := by
    obtain ⟨K₀, h⟩ := id hL
    exact ⟨K₀, h, fun f hf d => coeff_trivialLocalPresentation_expansion_mem hL K₀ f hf d, fun m hm => by simp at hm, fun m hm => by simp at hm,
      fun m hm => by simp at hm, List.Pairwise.nil⟩

end Desingularization.SemistableReduction.LevelSubrings.LaurentSeriesValuedField
