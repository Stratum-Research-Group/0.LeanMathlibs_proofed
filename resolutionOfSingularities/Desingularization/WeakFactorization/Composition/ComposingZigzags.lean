import Desingularization.WeakFactorization.Composition.SymmetryAndSideResolutions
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
namespace Desingularization.WeakFactorization.Composition
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.Gluing
universe u

open scoped Pointwise in
private theorem isCoherentIdeal_mulIdeal_of {k K : Type u} [Field k] [Field K] [Algebra k K]
    {Y : _root_.Desingularization.LogRegularModels.Model k K}
    {I D : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (hI : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I)
    (hD : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y D) :
    _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y (mulIdeal I D) := by
  unfold _root_.Desingularization.LogRegularModels.IsCoherentIdeal at hI hD ⊢
  intro A hA hAY
  obtain ⟨S, hSf, hSA, ⟨f, hfS, hf0⟩, hS⟩ := hI A hA hAY
  obtain ⟨T, hTf, hTA, ⟨g, hgT, hg0⟩, hT⟩ := hD A hA hAY
  refine ⟨S * T, hSf.mul hTf, ?_, ⟨f * g, Set.mul_mem_mul hfS hgT, mul_ne_zero hf0 hg0⟩, ?_⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact A.mul_mem (hSA ha) (hTA hb)
  · intro R hR
    have hset : mulIdeal I D R =
        _root_.Desingularization.LogRegularModels.spanIn R (I R * D R) := by
      unfold mulIdeal
      congr 1
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_mul]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        exact ⟨a, ha, b, hb, rfl⟩
      · rintro ⟨a, ha, b, hb, rfl⟩
        exact ⟨a, ha, b, hb, rfl⟩
    rw [hset, hS R hR, hT R hR]
    unfold _root_.Desingularization.LogRegularModels.spanIn
    rw [← Submodule.span_mul_span, Submodule.span_eq, Submodule.span_eq, Submodule.span_mul_span]

theorem compose : Desingularization.WeakFactorization.WallCrossing.WallZigzagComposition'.{u} := by
  unfold Desingularization.WeakFactorization.WallCrossing.WallZigzagComposition'
  intro h1 h2 h3 h4 hT k K L _ _ _ _ _ _ F Y I D₂ Wd Xm Xp Dm Dp hY hYr hI hD hsnc hP hbd hXm hXp
  have hID := isCoherentIdeal_mulIdeal_of hI hD
  obtain ⟨N', hN, hNw, hch, Dt, hWt⟩ := weights_exist F Y (mulIdeal I D₂) Wd hY hID
  haveI : Nonempty (ToricChart k K) := ⟨⟨⊥, 0, 0, 0, le_rfl, le_rfl, 0, 1⟩⟩
  choose! ch hchx using hch
  obtain ⟨Jp, hJpc, hJp1, hJpr, -, hzp, hJps, hJpt⟩ :=
    exists_side_resolution_at (h1 k) weightedModel_dominates_both_chambers
      ChamberResolutionModel.isModel_of_isChamberResolution exists_weightedModel_dominated_of_principal
      weight_variable_mem_weightRange F Y (mulIdeal I D₂) D₂ Wd N' ch Dt hY hID hN hNw hchx hWt 1
      (Or.inl rfl) Xp Dp (by rw [if_pos rfl]; exact hXp) hD hP
      (h3 k F Y I D₂ Wd Wd.plus Xp Dp hY hI hD hP (Or.inr rfl) hXp hbd)
  obtain ⟨Jm, hJmc, hJm1, hJmr, -, hzm, hJms, hJmt⟩ :=
    exists_side_resolution_at (h1 k) weightedModel_dominates_both_chambers
      ChamberResolutionModel.isModel_of_isChamberResolution exists_weightedModel_dominated_of_principal
      weight_variable_mem_weightRange F Y (mulIdeal I D₂) D₂ Wd N' ch Dt hY hID hN hNw hchx hWt (-1)
      (Or.inr rfl) Xm Dm (by rw [if_neg (by decide)]; exact hXm) hD hP
      (h3 k F Y I D₂ Wd Wd.minus Xm Dm hY hI hD hP (Or.inl rfl) hXm hbd)
  have hOffW := h2 k F Y I D₂ Wd N' Dt hY hI hD hWt hbd
  have hz := h4 k hT K Y (mulIdeal I D₂) D₂ _ Dt Jp Jm hY hID hWt.1 hWt.2.1 hWt.2.2.1 hWt.2.2.2.2.1
    hWt.2.2.2.2.2.1 hJpc hJp1 hJpr hJps hJpt hJmc hJm1 hJmr hJms hJmt hD hP hOffW
  exact Relation.ReflTransGen.trans (Relation.ReflTransGen.trans hzm (zigzag_symm hz)) (zigzag_symm hzp)

end Desingularization.WeakFactorization.Composition
