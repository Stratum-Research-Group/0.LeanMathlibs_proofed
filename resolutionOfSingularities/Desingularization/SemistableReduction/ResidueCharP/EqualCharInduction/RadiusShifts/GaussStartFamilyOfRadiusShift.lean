import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamilyForHahnGround
import Desingularization.SemistableReduction.ResidueCharP.EqualCharAmbientFields.CharPOpenGround
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.HahnFields.StandingHypotheses
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.HahnInductionDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.GaussStartFamilyDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.BackwardStabilityDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.RadiusShifts.LargeCompleteAmbientField
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.RadiusShifts.EquivariantTranslationDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.RadiusShifts.ChartShiftFixingAdjoined
open Set
open MvPolynomial
open IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction
universe u

theorem existsGaussStartFamily_of_radiusShift_of_chartShiftFixing (hA : ExistsRadiusShiftNotNear.{u}) (hF : ExistsChartShiftFixingAdjoined.{u}) (hLargeCompleteAmbientField : LargeCompleteAmbientField.{u}) : PushedFamily.ExistsGaussStartFamily.{u} := by
  intro kk _ _ gr _ κ _ _ _ _ p _ _ hrk hH K₀ jT T hK₀ hTG hT0 hMonomialLocalUnif0 K hKeq hValFieldFinite hMonomialLocalUniformization hFull hPos N a j₀ ha M hM hMfin
  have : IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ) := hahnField_isAlgClosed κ
  obtain ⟨hBig, hComp⟩ := hLargeCompleteAmbientField kk gr κ p hrk hH
  have : IsAlgClosed gr.Eb := hBig.ground.1
  have : CharP gr.Eb p := charP_of_injective_algebraMap (algebraMap kk gr.Eb).injective p
  obtain ⟨C, j, hfix⟩ := hF kk gr κ p hrk hH K₀ jT T hK₀ hTG hT0 hMonomialLocalUnif0 K hKeq hValFieldFinite hMonomialLocalUniformization hFull hPos
  obtain ⟨r, hr0, hr1, hgood, hne⟩ := hA kk gr κ p hrk hH K hValFieldFinite hMonomialLocalUniformization hFull C j
  have hg : ValuationCharts.GroundFields.IsGround gr.Eb (AbsorbingWords.RealHahnSeriesField κ) (normValuation (AbsorbingWords.RealHahnSeriesField κ)) := hBig.ground
  have hw : HenselianValuations.IsAdmissibleBase gr.Eb (AbsorbingWords.RealHahnSeriesField κ) (normValuation (AbsorbingWords.RealHahnSeriesField κ)) := Or.inr hBig.ground
  obtain ⟨θ, G, hstd⟩ := (ValuationCharts.GroundFields.chartHasStandardPresentation hg K C).2
  have hPS := ValuationCharts.GroundFields.existsUniquePointWithCoordinates_of_isGround hg
  have hHenselizationImmediate := HenselianValuations.HenselizationAndKrasner.henselizationIsImmediateField hw
  have hHF := HenselianValuations.HenselizationAndKrasner.henselizationProperties p hw
  have hK : Algebra.EssFiniteType gr.Eb K := hValFieldFinite.1
  obtain ⟨b, hb⟩ := hBig.gauss M hMfin 1 (fun _ => r) (fun _ => hr0)
  have hbu : b = ![b 0] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
  rw [hbu] at hb
  set u := b 0
  have hu := isGaussTuple_of_le hM hb
  have hfin' : Algebra.trdeg gr.Eb (K ⊔ gr.Eb⟮u⟯ : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) < Cardinal.aleph0 :=
    trdeg_sup_adjoin_finite hK {u} (finite_singleton u)
  have hfin : Algebra.trdeg gr.Eb (adjoinParams (K ⊔ gr.Eb⟮u⟯) a) < Cardinal.aleph0 :=
    trdeg_sup_adjoin_finite (essFiniteType_sup_adjoin hK {u} (finite_singleton u)) _ (finite_range a)
  have hK' : adjoinParams K ![u] = K ⊔ gr.Eb⟮u⟯ := by
    have : range (![u] : Fin 1 → AbsorbingWords.RealHahnSeriesField κ) = {u} := by
      ext x; simp
    simp only [adjoinParams, this]
  obtain ⟨Φ, hD, hgrp, hgtr, hgu, hfixg⟩ := exists_parameterFamily_aut_eq_self_of_shift_invariant hBig hHenselizationImmediate hHF hPS C j hstd hr0 hr1 hgood hne
    a j₀ ha hu hfin hfin' (adjoinParams K ![u]) hK'
  have hTK : ∀ i, T i ∈ K := fun i => by
    rw [hKeq]
    exact (le_sup_right : adjoin gr.Eb (range T) ≤ adjoinParams K₀ T) (subset_adjoin gr.Eb _ ⟨i, rfl⟩)
  refine ⟨u, r, hr0, hr1, ?_, Φ, hD, hgrp, hgtr, hgu, fun i =>
    hfixg (T i) (hTK i) fun P Q b hP hb' hsh hsg f hf => hfix P Q b hP hb' hsh hsg i f hf⟩
  convert hb using 2 with i
  rw [Subsingleton.elim i 0]
  rfl

end Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation
