import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdmissibleTorusExistence
import Desingularization.SemistableReduction.ResidueCharP.EqualCharAmbientFields.CharPOpenGround
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.HahnFields.StandingHypotheses
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedFamily
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.BackwardStabilityDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedEmbeddingDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.RadiusShifts.LargeCompleteAmbientField
noncomputable section
open IntermediateField
open Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.PushedFamily
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple
section
variable {kk : Type u} [Field kk] [IsAlgClosed kk] {gr : Desingularization.SemistableReduction.LevelIdeals.RankOneBase kk} [Desingularization.SemistableReduction.EqualCharHahnFields.GroundWithCoefficientField gr] {κ : Type u} [Field κ] [Algebra kk κ] [IsAlgClosed κ]
  [Algebra gr.Eb (AbsorbingWords.RealHahnSeriesField κ)] {p : ℕ} [Fact p.Prime] [CharP kk p]
variable {K₀ : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)} {j : ℕ} {T : Fin j → AbsorbingWords.RealHahnSeriesField κ} {N n nA : ℕ}
  {a : Fin N → AbsorbingWords.RealHahnSeriesField κ} {FF : Fin n → ParameterFamily (adjoinParams K₀ T) a}
  {ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) (adjoinParams K₀ T)) (AbsorbingWords.RealHahnSeriesField κ) 1} {X : ChartTower p (adjoinParams K₀ T) a FF ℓA}

theorem exists_isPushedTorus_of_familyExtension (hLargeCompleteAmbientField : Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.LargeCompleteAmbientField.{u}) (hFE : FamiliesExtendToGaussExtensions gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (Y : PushedEmbedding X)
    (h : Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.PushedFamily.PushedFamilyHypotheses K₀ T a FF ℓA X Y) :
    ∃ τ : ParameterFamily Y.Q.fieldRange (Fin.append a Y.c), Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.PushedFamily.IsPushedTorus Y τ := by
  classical
  obtain ⟨hBig, hC⟩ := hLargeCompleteAmbientField kk gr κ p h.inf h.hahn
  have := hC
  have hKess : Algebra.EssFiniteType gr.Eb (adjoinParams K₀ T) := by
    have h0 := h.ess
    rw [IntermediateField.essFiniteType_iff] at h0 ⊢
    obtain ⟨t0, ht0⟩ := h0
    refine ⟨t0 ∪ Finset.univ.image T, ?_⟩
    rw [Finset.coe_union, adjoin_union, ht0, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hKQ : Algebra.EssFiniteType gr.Eb (ThetaPushOnChart.baseFieldImage Y) := by
    have := hKess
    exact Algebra.EssFiniteType.of_surjective
      ((Y.Q.comp (IntermediateField.inclusion (le_sup_left : adjoinParams K₀ T ≤ adjoinParams (adjoinParams K₀ T) ![Y.u]))).codRestrict
        (ThetaPushOnChart.baseFieldImage Y).toSubalgebra (fun x => AlgHom.mem_fieldRange.2 ⟨x, rfl⟩))
      (by rintro ⟨z, hz⟩; obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hz; exact ⟨x, rfl⟩)
  have hle : ThetaPushOnChart.baseFieldImage Y ≤ Y.Q.fieldRange := fun z hz => by
    obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hz
    exact AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
  have hg1 : IsGaussTuple (normValuation _) (ThetaPushOnChart.baseFieldImage Y).val (Fin.append a Y.c) 1 :=
    isGaussTuple_of_le hle (isGaussTuple_fieldRange_embedding henselianIsRestrictedPowerSeries Y h.ga)
  have hF := ((hFE hBig (ThetaPushOnChart.baseFieldImage Y) (N + X.e) (Fin.append a Y.c) hKQ hg1).1 1 ![Y.u] ![Y.ru]
    (fun i => by fin_cases i; exact Y.ru_pos) (ThetaPushOnChart.isGaussTuple_gaussVariable henselianIsRestrictedPowerSeries Y)).2.2 0
    (by have := h.e_pos; omega)
  obtain ⟨τ, ⟨l, hfix, hu⟩, hgrp⟩ := hF
  obtain ⟨τ', hg, hgrp'⟩ := ThetaPushOnChart.exists_parameterFamily_of_eq (ThetaPushOnChart.adjoinParams_gaussVariable_eq_fieldRange Y) τ
  refine ⟨τ', ⟨fun f hf => ?_, l, ?_⟩, hgrp' hgrp⟩
  · rw [hg]; exact hfix _ (AlgHom.mem_fieldRange.2 ⟨⟨f, hf⟩, rfl⟩)
  · rw [hg]; simpa using hu 0

end
end Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.PushedFamily
