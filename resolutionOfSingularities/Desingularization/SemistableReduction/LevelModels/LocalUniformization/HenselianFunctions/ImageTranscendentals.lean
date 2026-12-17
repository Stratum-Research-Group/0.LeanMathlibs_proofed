import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.MonomialUniformizationOfTorusAction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushedEmbeddings
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilityProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.IsometricAlgEquivExtension
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.FramedRing
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamily
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussVariableShiftParams
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianRestrictedPowerSeries
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ParameterFamilies
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HahnFieldAlgClosed
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace CompatibleFamilies
namespace ImageTranscendentals

section
variable {kk : Type u} [Field kk] {gr : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {κ : Type u} [Field κ] [Algebra kk κ] [Algebra gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)]
variable {p : ℕ} {K₀ : IntermediateField gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)} {j : ℕ} {T : Fin j → Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ} {N n nA : ℕ}
  {a : Fin N → Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation _) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T)) (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) a FF ℓA}

theorem base_le_adjoinParams_gaussVariable (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) : K₀ ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) ![Y.u] := le_sup_left.trans le_sup_left

theorem param_mem_adjoinParams_gaussVariable (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (i : Fin j) : T i ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) ![Y.u] :=
  (le_sup_left : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) ![Y.u]) (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.mem_sup_adjoin_range_self K₀ T i)

noncomputable abbrev baseFieldImage (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) : IntermediateField gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) :=
  (Y.Q.comp (IntermediateField.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.base_le_adjoinParams_gaussVariable Y))).fieldRange

noncomputable def imageTranscendentals (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) : Fin j → Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ := fun i => Y.Q ⟨T i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.param_mem_adjoinParams_gaussVariable Y i⟩

noncomputable def imageTranscendentalsSnoc (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) : Fin (j + 1) → Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ := Fin.snoc (α := fun _ => Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.imageTranscendentals Y) Y.u

@[simp] theorem imageTranscendentalsSnoc_last (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.imageTranscendentalsSnoc Y (Fin.last j) = Y.u := by simp [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.imageTranscendentalsSnoc]
@[simp] theorem imageTranscendentalsSnoc_castSucc (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (i : Fin j) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.imageTranscendentalsSnoc Y i.castSucc = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.imageTranscendentals Y i := by simp [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ImageTranscendentals.imageTranscendentalsSnoc]

def castField {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {L L' : IntermediateField k Ω}
    (h : L = L') {M : ℕ} {b : Fin M → Ω} (Φ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily L b) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily L' b where
  g := Φ.g
  iso := Φ.iso
  map_param := Φ.map_param
  hens_eq := by cases h; exact Φ.hens_eq

end
end ImageTranscendentals
end CompatibleFamilies
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
