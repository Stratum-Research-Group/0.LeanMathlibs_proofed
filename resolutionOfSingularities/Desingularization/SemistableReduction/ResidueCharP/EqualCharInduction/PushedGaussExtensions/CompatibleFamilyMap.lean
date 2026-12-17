import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CompatibleFamilyMapExistence
import Desingularization.SemistableReduction.ResidueCharP.EqualCharAmbientFields.CharPOpenGround
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.HahnFields.StandingHypotheses
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedFamily
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedFamilyOfCompatibleMap
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.BackwardStabilityDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedEmbeddingDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.RadiusShifts.LargeCompleteAmbientField
open Set
open MvPolynomial
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.PushedFamily
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple

section
variable {kk : Type u} [Field kk] [IsAlgClosed kk] {gr : Desingularization.SemistableReduction.LevelIdeals.RankOneBase kk} [Desingularization.SemistableReduction.EqualCharHahnFields.GroundWithCoefficientField gr] {κ : Type u} [Field κ] [Algebra kk κ] [IsAlgClosed κ]
  [Algebra gr.Eb (AbsorbingWords.RealHahnSeriesField κ)] {p : ℕ} [Fact p.Prime] [CharP kk p]
variable {K₀ : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)} {j : ℕ} {T : Fin j → AbsorbingWords.RealHahnSeriesField κ} {N n nA : ℕ}
  {a : Fin N → AbsorbingWords.RealHahnSeriesField κ} {FF : Fin n → ParameterFamily (adjoinParams K₀ T) a}
  {ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) (adjoinParams K₀ T)) (AbsorbingWords.RealHahnSeriesField κ) 1} {X : ChartTower p (adjoinParams K₀ T) a FF ℓA}

theorem exists_isCompatibleFamilyMap (hLargeCompleteAmbientField : Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.LargeCompleteAmbientField.{u}) (hLH : ChartPointsExtendToHenselization gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (hP1 : ExistsProductChart gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (Y : PushedEmbedding X)
    (H : PushedFamilyHypotheses K₀ T a FF ℓA X Y) (hIso : FamilyPreservesGaussNorm Y) :
    ∀ t, ∃ Φ₁, IsCompatibleFamilyMap Y t Φ₁ := by
  have hLargeCompleteAmbientField := hLargeCompleteAmbientField kk gr κ p H.inf H.hahn
  haveI : IsAlgClosed gr.Eb := gr.ground.1
  have : CompleteSpace (AbsorbingWords.RealHahnSeriesField κ) := hLargeCompleteAmbientField.2
  have : IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ) := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.hahnField_isAlgClosed κ
  have hw : HenselianValuations.IsAdmissibleBase gr.Eb (AbsorbingWords.RealHahnSeriesField κ) (normValuation _) := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExtendedAction.isAdmissibleBase_of_isLargeExtension hLargeCompleteAmbientField.1
  have hHenselizationIsImmediate : HenselianValuations.HenselizationIsImmediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ) (normValuation _) := HenselianValuations.HenselizationAndKrasner.henselizationIsImmediateField hw
  have hg1 := isGaussTuple_fieldRange_embedding henselianIsRestrictedPowerSeries Y H.ga
  have hKfin : Algebra.trdeg gr.Eb (adjoinParams K₀ T) < Cardinal.aleph0 := by
    have := H.ess
    exact trdeg_sup_adjoin_range_finite K₀ (trdeg_lt_aleph0 gr.Eb K₀) T
  have hPt := existsUniquePoint_of_isGaussTuple hP1 hLH Y H.preserves_center_lowers_corank hg1 H.ga
  have hSex : ∃ S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing gr.Eb (normValuation (AbsorbingWords.RealHahnSeriesField κ))) (AbsorbingWords.RealHahnSeriesField κ), (S : Set (AbsorbingWords.RealHahnSeriesField κ)) = localHenselization (normValuation _) (productChartRing X.C₂ a) ∧
      ∀ f ∈ S, normValuation _ f = 1 → f⁻¹ ∈ S := by
    obtain ⟨C', hC'R, -⟩ := hP1 (adjoinParams K₀ T) X.C₂ N a H.ga
    obtain ⟨⟨S, hS, -, -, hinv⟩, -⟩ := chartHenselizationIsLocalIdempotent_of_chartRingsNormal hLargeCompleteAmbientField.1.ground (ValuationCharts.GroundFields.chartRingsNormal_of_perfectField (normValuation _) hw) (adjoinParams (adjoinParams K₀ T) a) C'
    exact ⟨S, by rw [hS, hC'R], hinv⟩
  have hCU : ∀ Qa : adjoinParams (adjoinParams K₀ T) a →ₐ[gr.Eb] AbsorbingWords.RealHahnSeriesField κ,
      (∀ f : adjoinParams K₀ T, Qa (IntermediateField.inclusion le_sup_left f) = restrictToBase Y f) →
      (∀ i, Qa ⟨a i, mem_adjoinParams i⟩ = a i) →
      IsGaussTuple (normValuation _) Qa.fieldRange.val (Fin.append Y.c ![Y.u]) (Fin.append 1 ![Y.ru]) := by
    intro Qa hQK hQa_a
    have hKQ : ThetaPushOnChart.baseFieldImage Y ≤ Y.Q.fieldRange := by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩
    have h1 : IsGaussTuple (normValuation _) (ThetaPushOnChart.baseFieldImage Y).val (Fin.append a Y.c) (Fin.append 1 1) := by
      rw [append_one_one]; exact isGaussTuple_of_le hKQ hg1
    have hc : IsGaussTuple (normValuation _) (adjoinParams (ThetaPushOnChart.baseFieldImage Y) a).val Y.c 1 := isGaussTuple_sup_adjoin_of_append h1
    have hu : IsGaussTuple (normValuation _) (adjoinParams (adjoinParams (ThetaPushOnChart.baseFieldImage Y) a) Y.c).val ![Y.u] ![Y.ru] := by
      rw [adjoinParams_adjoinParams]; exact ThetaPushOnChart.isGaussTuple_gaussVariable henselianIsRestrictedPowerSeries Y
    have hcu := isGaussTuple_append hc hu
    refine isGaussTuple_of_le ?_ hcu
    rintro _ ⟨x, rfl⟩
    refine map_mem_of_mem_base_of_mem_generators (L₀ := adjoinParams K₀ T) (s := range a) Qa (adjoinParams (ThetaPushOnChart.baseFieldImage Y) a) (fun x hx => ?_) (fun x hx => ?_) x
    · rw [show (⟨x, _⟩ : adjoinParams (adjoinParams K₀ T) a) = IntermediateField.inclusion le_sup_left ⟨x, hx⟩ from rfl, hQK]
      exact (le_sup_left : ThetaPushOnChart.baseFieldImage Y ≤ adjoinParams (ThetaPushOnChart.baseFieldImage Y) a) ⟨⟨x, hx⟩, rfl⟩
    · obtain ⟨i, rfl⟩ := hx
      rw [show (⟨a i, _⟩ : adjoinParams (adjoinParams K₀ T) a) = ⟨a i, mem_adjoinParams i⟩ from rfl, hQa_a]
      exact (le_sup_right : adjoin gr.Eb _ ≤ adjoinParams (ThetaPushOnChart.baseFieldImage Y) a) (subset_adjoin gr.Eb _ ⟨i, rfl⟩)
  exact exists_isCompatibleFamilyMap_of_isLargeExtension hLargeCompleteAmbientField.1 hLH hP1 hHenselizationIsImmediate Y H.preserves_center_lowers_corank hg1 H.ga hKfin hIso hPt hSex hCU
    (fun t S hS hSinv π hπ g₁ hg₁n hg₁a hg₁R => map_point_aut_symm_of_map_point_aut Y t S hS hSinv π hπ g₁ hg₁n hg₁a hg₁R)
    (fun t S hS hSinv π hπ Qa hQK hQa_a hQa σ₁ hσR g₁ hg₁ =>
      map_embedding_eq_extension_aut_of_comp_eq Y H.preserves_center_lowers_corank hg1 H.ga t S hS hSinv π hπ Qa hQK hQa_a hQa σ₁ hσR g₁ hg₁)

end
end Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily.PushedFamily
