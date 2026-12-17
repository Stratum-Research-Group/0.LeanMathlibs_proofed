import Desingularization.WeakFactorization.WeightedModels.LocalDegreeZeroPart
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecompositionSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ConductorSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization.WeightedModels

universe u

theorem weighted_model_exists_of_toric_hypotheses (hC : NormalizedChartsExist.{u}) (hT : ExistsToricPointOnBlowup.{u}) (hG : GoodOfToricPoint.{u}) (hA : WeightIdealProductIsIdeal.{u})
    (hDI : WallDivisorIdealIsIdeal.{u}) (hDR : WallDivisorRadicalEq.{u}) (hO : WeightProductOffLocus.{u}) : WeightedModelExists.{u} := by
  intro k K L _ hperf _ _ _ _ F Y I Wd hY hI
  have : Desingularization.PerfectBaseField k := ⟨hperf⟩
  obtain ⟨N0, hN0⟩ := hC F Y I Wd
  have hN'pos : 0 < max N0 Wd.weightBound := lt_of_lt_of_le Wd.weightBound_pos (le_max_right _ _)
  have hcharts : ∀ R0 ∈ Wd.space, ∃ C : ToricChart k K, C.IsChartAt F Wd R0 ∧ C.IsNormalized (max N0 Wd.weightBound) := by
    intro R0 hR0
    obtain ⟨C, hCa, hCn⟩ := hN0 R0 hR0
    exact ⟨C, hCa, normalized_mono (le_max_left _ _) hCn⟩
  have hIdl : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Wd.space
      (idealProduct (weightIdeal F Wd.charts) (weightRange (max N0 Wd.weightBound))) :=
    hA F Wd.base Wd.space Wd.charts Wd.cover _ (sum_weightRange_eq_zero _)
      (fun l _ R0 hR0 => Wd.weightIdeal_ne_zero l R0 hR0)
  have hWall : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Wd.space (wallDivisorIdeal F Wd.charts Wd.boundary) :=
    hDI F Wd.base Wd.space Wd.charts Wd.boundary Wd.cover Wd.isVariety_base Wd.isVariety_space
      Wd.isIdeal_boundary Wd.invariant_boundary Wd.weightIdeal_ne_zero
  have hWW : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Wd.space
      (weightedWallDivisorIdeal F Wd.charts Wd.boundary (max N0 Wd.weightBound)) :=
    ((_root_.Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k).ops hWall hIdl).1
  have hvar := (_root_.Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).var
    Wd.isVariety_space hIdl
  have hNV : _root_.Desingularization.LogRegularModels.IsNormalVariety (weightedModel F Wd (max N0 Wd.weightBound)) := hvar.1
  have hLO : _root_.Desingularization.SemistableReduction.BirationalAlgebra.LiesOver
      (weightedModel F Wd (max N0 Wd.weightBound)) Wd.space := hvar.2.1.1
  have hpoint : ∀ R ∈ weightedModel F Wd (max N0 Wd.weightBound), ∀ R0 ∈ Wd.space,
      _root_.Desingularization.LogRegularModels.Dominates R R0 → ∀ (Ch : ToricChart k K), Ch.IsChartAt F Wd R0 →
      Ch.IsNormalized (max N0 Wd.weightBound) → ∀ (g : ℤ → Fin Ch.dim → ℤ) (κ : Fin Ch.dim → Fin Ch.dim → ℤ) (lj : Fin Ch.dim → ℤ),
      (∀ l ∈ weightRange (max N0 Wd.weightBound), g l ∈ Ch.exponentCone ∧ Ch.weight (g l) = l ∧
        _root_.Desingularization.LogRegularModels.spanIn R (Ch.monomial '' {m | m ∈ Ch.exponentCone ∧ Ch.weight m = l}) =
          _root_.Desingularization.LogRegularModels.spanIn R {Ch.monomial (g l)}) →
      (∀ (j : Fin Ch.dim), Ch.numBoundaryCoords ≤ (j : ℕ) → (j : ℕ) < Ch.numPolynomialCoords →
        lj j ∈ weightRange (max N0 Wd.weightBound) ∧ (∀ (i : Fin Ch.dim), (i : ℕ) < Ch.numPolynomialCoords → κ j i = 0) ∧
          Ch.coordWeight j = lj j + Ch.weight (κ j)) →
      ∃ T : ToricPoint Ch R (_root_.Desingularization.LogRegularModels.pullback Wd.space
          (weightedWallDivisorIdeal F Wd.charts Wd.boundary (max N0 Wd.weightBound))),
        (∀ (j : Fin Ch.dim), j ∈ T.freeCoords ↔ Ch.numBoundaryCoords ≤ (j : ℕ) ∧ (j : ℕ) < Ch.numPolynomialCoords ∧
          ¬_root_.Desingularization.LogRegularModels.IsUnitIn R (Ch.monomial (Pi.single j 1 - κ j - g (lj j)))) ∧
        ∀ j ∈ T.freeCoords, T.freeGenerator j = Pi.single j 1 - κ j - g (lj j) := by
    intro R hR R0 hR0 hd Ch hCh hN g κ lj hg hκ
    obtain ⟨T, hT1, hT2⟩ := exists_toric_point_at hT hR hR0 hd hCh hN g κ lj hg hκ
    have hrad := radical_clause_of_wall_divisor_radical hDR hR hR0 hd hCh (N' := max N0 Wd.weightBound)
    refine ⟨toricPointOfRadicalEq T ((radical_spanIn R _).trans hrad.symm), ?_, ?_⟩
    · exact hT1
    · exact hT2
  refine ⟨max N0 Wd.weightBound, hN'pos, le_max_right _ _, hcharts,
    _root_.Desingularization.LogRegularModels.pullback Wd.space
      (weightedWallDivisorIdeal F Wd.charts Wd.boundary (max N0 Wd.weightBound)),
    hNV, ?_, ?_, hO F Y I Wd _, isModel_weightedModel hO Wd hY hI _ hIdl, ?_, hWW, hIdl, fun _ _ => rfl, ?_⟩
  · exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ImageLattices.isIdealSheaf_pullback
      (_root_.Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k)
      Wd.isVariety_space hNV hLO hWW
  · intro R hR
    obtain ⟨_, R0, hR0, hd⟩ := isLocal_and_dominates_of_mem_normalized_blowup hR
    obtain ⟨Ch, hCh, hN⟩ := hcharts R0 hR0
    obtain ⟨g, hg⟩ := weighted_model_generators hIdl hR hR0 hd hCh
    have hw0 : Ch.weight 0 = 0 := by simpa using weight_sum Ch ∅ (fun _ => 0)
    obtain ⟨T, -, -⟩ := hpoint R hR R0 hR0 hd Ch hCh hN g (fun _ => 0) (fun j => Ch.coordWeight j) hg
      (fun j h1 h2 => ⟨weight_mem_weightRange hN hCh.2.2.2.1 j h1 h2, fun _ _ => rfl, by rw [hw0, add_zero]⟩)
    have hs : Ch.IsSmoothAt Ch.center := by rw [hCh.1]; exact hCh.2.2.2.2
    exact hG Ch R _ T hs
  · intro R hR h1
    exact one_mem_pull_wall_of_one_mem_pull hO Wd hY hI _ hR h1
  · intro R hR R0 hR0 hd Ch hCh hN
    have hloc := (isLocal_and_dominates_of_mem_normalized_blowup hR).1
    refine ⟨(radical_clause_of_wall_divisor_radical hDR hR hR0 hd hCh), ?_⟩
    intro g κ lj hg hκ
    refine hpoint R hR R0 hR0 hd Ch hCh hN g κ lj ?_ hκ
    intro l hl
    obtain ⟨h1, h2, h3⟩ := hg l hl
    refine ⟨h1, h2, ?_⟩
    rw [← h3, _root_.Desingularization.SemistableReduction.SchemeModels.ValuationCenters.pull_eq_spanIn_of_dominates
      Wd.isVariety_space hloc hR0 hd, hCh.2.1 l, spanIn_spanIn_of_le hd.1]

end Desingularization.WeakFactorization
