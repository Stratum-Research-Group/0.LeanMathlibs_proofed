import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AdjoinParams
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamilyForHahnGround
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.LargeCompleteHahnField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ChartShiftFixingParameters
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.BoundaryResidueCoord

universe u

theorem existsChartShiftFixingParams_of_hahnFieldIsLarge (hHahnFieldIsLargeAndComplete : HahnFieldIsLargeAndComplete.{u}) : ExistsChartShiftFixingParams.{u} := by
  intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH K₀ jT T hK₀ hTG hT0 hMonomialLocalUnifBase K hKeq hValFieldFiniteType hMonomialLocalUniformization hFull hPos
  have : IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ) := hahnField_isAlgClosed κ
  obtain ⟨hBig, -⟩ := hHahnFieldIsLargeAndComplete kk gr κ p hrk hH
  have : IsAlgClosed gr.Eb := hBig.ground.1
  have hg : ValuationCharts.GroundFields.IsGround gr.Eb (AbsorbingWords.RealHahnSeriesField κ) (normValuation (AbsorbingWords.RealHahnSeriesField κ)) := hBig.ground
  have hw : HenselianValuations.IsAdmissibleBase gr.Eb (AbsorbingWords.RealHahnSeriesField κ) (normValuation (AbsorbingWords.RealHahnSeriesField κ)) := Or.inr hBig.ground
  have hE0 : HasMonomialLocalUniformization (normValuation (AbsorbingWords.RealHahnSeriesField κ)) K₀ := by
    have := hMonomialLocalUnifBase K₀.val
    rwa [IntermediateField.fieldRange_val] at this
  obtain ⟨A, hA, -⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.exists_isAffineModel (w := normValuation (AbsorbingWords.RealHahnSeriesField κ)) K₀ hK₀ ∅ (by simp)
  obtain ⟨C₀, -, -⟩ := hE0 A hA ∅ (by simp)
  obtain ⟨C, -, hChartFixesParam⟩ := exists_chart_adjoinParams_of_isGaussTuple hw (HenselianValuations.HenselizationAndKrasner.abhyankarInequality hw) (ValuationCharts.GroundFields.ratRankResTrdegOfGaussExtension_of_isGround hg)
    (ValuationCharts.GroundFields.perronMultiplicative hg) ValuationCharts.GroundFields.chartExtendsSameResidue ValuationCharts.GroundFields.chartExtendsTranscendentalResidue K₀ C₀ jT T
    (fun i => ‖T i‖₊) hTG (fun i => by simpa using hT0 i)
  subst hKeq
  have hc0 : 0 < C.c := by
    have := hPos
    unfold HasPositiveCorank at this
    rw [← C.dim_eq, ← C.r_eq, ← C.s_eq] at this
    have : C.r + C.s < C.r + C.c + C.s := by exact_mod_cast this
    omega
  refine ⟨C, ⟨0, hc0⟩, fun P Q b hP hb hsh hsg i f hf => ?_⟩
  obtain ⟨hz, h⟩ := eq_of_mem_adjoin_of_eqOn P Q (S := Set.range C.x ∪ Set.range C.W) (by
    rintro _ (⟨l, rfl⟩ | ⟨l, rfl⟩)
    · refine ⟨C.mem_field_of_mem_ring (C.x_mem l).1, ?_⟩
      have := hsh.2 (Sum.inl l) ⟨C.x l, C.mem_field_of_mem_ring (C.x_mem l).1⟩ rfl
      simpa using this
    · refine ⟨C.mem_field_of_mem_ring (C.W_mem l), ?_⟩
      have := hsh.2 (Sum.inr (Sum.inr l)) ⟨C.W l, C.mem_field_of_mem_ring (C.W_mem l)⟩ rfl
      simpa using this) (hChartFixesParam i)
  have e : f = ⟨T i, hz⟩ := Subtype.ext hf
  rw [e]
  exact h

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
