import Desingularization.WeakFactorization.WallCrossing.Zigzags.SideToricZigzags
import Desingularization.WeakFactorization.WallCrossing.ToricLinks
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
namespace Desingularization.WeakFactorization.WallCrossing
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.WeakFactorization Desingularization.WeakFactorization Desingularization.WeakFactorization.ToroidalFans Desingularization.WeakFactorization.MonomialFans.ModelComposition Desingularization.WeakFactorization.WallCrossing.Zigzags

universe u

variable (k : Type u) [Field k]

private lemma monomial_congr_of_eq {K : Type u} [Field K] [Algebra k K] {π π' J : LogRegularModels.IdealSheaf k K}
    {R : Subalgebra k K} (h : π R = π' R) (hJ : LogRegularModels.IsMonomialIdeal π' J R) :
    LogRegularModels.IsMonomialIdeal π J R := by
  unfold LogRegularModels.IsMonomialIdeal LogRegularModels.monomials at *
  rw [h]
  exact hJ

private lemma snc_congr_of_eq {K : Type u} [Field K] [Algebra k K] {π π' : LogRegularModels.IdealSheaf k K}
    {R : Subalgebra k K} (h : π R = π' R) (hS : LogRegularModels.IsRegularWithNormalCrossings π' R) :
    LogRegularModels.IsRegularWithNormalCrossings π R := by
  unfold LogRegularModels.IsRegularWithNormalCrossings at *
  rw [h]
  exact hS

theorem wall_zigzag_of_toric_link [Desingularization.PerfectBaseField k] (hL : ToricZigzagWithBoundary.{u} k) (hSub : PermissibleCenterOfSubDivisor.{u} k) (_hSS : SncOfPrincipalOff.{u} k) :
    WallZigzagOfFanWithBoundary.{u} k := by
  intro hTWF K _ _ Y I D₂ W D Jp Jm hY hI hW hD hG hWM hWD hJp hJpo hregp hsncp htorp hJm hJmo hregm hsncm htorm
    hD₂ hpr hOff
  have hBT : BarycentricTowerExists.{u} k :=
    BarycentricBlowups.barycentricTowerExists_of_createdStrataBlowup k
      (StratumCharts.strata_of_normalizedBlowup_of_stratum k)
  obtain ⟨Mp, Bp, mp, ξp, hMp, hMpm, hZp, hSp, hModp, hBIp, hBp, hBdp, hOffp⟩ :=
    exists_side_toric_zigzag k hSub K Y I D₂ W D Jp hY hI hW hD hG hWM hWD hBT hJp hJpo hregp hsncp htorp hD₂ hpr hOff
  obtain ⟨Mm, Bm, mm, ξm, hMm, hMmm, hZm, hSm, hModm, hBIm, hBm, hBdm, hOffm⟩ :=
    exists_side_toric_zigzag k hSub K Y I D₂ W D Jm hY hI hW hD hG hWM hWD hBT hJm hJmo hregm hsncm htorm hD₂ hpr hOff
  obtain ⟨K', _, _, hK'reg, hK'snc, ⟨L₁, hL₁, hL₁m, hL₁eq⟩, ⟨L₂, hL₂, hL₂m, hL₂eq⟩⟩ :=
    refinement_link k K W D Mp Mm hW hD hG hMp hMpm hMm hMmm
  have key : ∀ (M B : LogRegularModels.IdealSheaf k K) (m : ℕ) (ξ : Fin m → Subalgebra k K)
      (L : LogRegularModels.IdealSheaf k K),
      SncSimplicial (LogRegularModels.normalizedBlowup W M) B ξ →
      IsModel Y I (LogRegularModels.normalizedBlowup W M) →
      (∀ R ∈ LogRegularModels.normalizedBlowup W M, (1 : K) ∈ LogRegularModels.pullback Y I R → (1 : K) ∈ B R) →
      (∀ R ∈ LogRegularModels.normalizedBlowup W M, B R = LogRegularModels.pullback W D R) →
      (∀ R, IsLocalSubalgebra R → (∃ R₀ ∈ LogRegularModels.normalizedBlowup W M, LogRegularModels.Dominates R R₀) →
        LogRegularModels.pullback (LogRegularModels.normalizedBlowup W M) B R = LogRegularModels.pullback W D R) →
      LogResolution.RegularSystemMonomials.OneMemOfOneMem (LogRegularModels.normalizedBlowup W M) B
        (LogRegularModels.pullback Y D₂) →
      LogRegularModels.IsCoherentIdeal (LogRegularModels.normalizedBlowup W M) L →
      (∀ R ∈ LogRegularModels.normalizedBlowup W M, LogRegularModels.IsMonomialIdeal (LogRegularModels.pullback W D) L R) →
      LogRegularModels.normalizedBlowup (LogRegularModels.normalizedBlowup W M) L = LogRegularModels.normalizedBlowup W K' →
      ZigzagWithBoundary Y I D₂ (LogRegularModels.normalizedBlowup W K') (LogRegularModels.normalizedBlowup W M) := by
    intro M B m ξ L hS hMod hBI hB hBd hO hLc hLm hLeq
    rw [← hLeq]
    refine hL hTWF K Y I D₂ (LogRegularModels.normalizedBlowup W M) B m ξ L hY hI hS hMod hBI hLc
      (fun R hR => monomial_congr_of_eq k (hB R hR) (hLm R hR)) (hLeq ▸ hK'reg) (fun R hR => ?_) hD₂ hpr hO
    obtain ⟨R₀, hR₀, hdom⟩ := LogCharts.NormalizedBlowupCharts.exists_dominated_of_mem_normalizedBlowup hR
    have hloc : IsLocalSubalgebra R := by
      have hreg : IsRegularLocalRing R := hK'reg R (hLeq ▸ hR)
      exact Localizations.isLocalSubalgebra_iff_isLocalRing.mpr inferInstance
    exact snc_congr_of_eq k (hBd R hloc ⟨R₀, hR₀, hdom⟩) (hK'snc R (hLeq ▸ hR))
  have h₁ := key Mp Bp mp ξp L₁ hSp hModp hBIp hBp hBdp hOffp hL₁ hL₁m hL₁eq
  have h₂ := key Mm Bm mm ξm L₂ hSm hModm hBIm hBm hBdm hOffm hL₂ hL₂m hL₂eq
  exact Relation.ReflTransGen.trans (zigzag_symm hZp)
    (Relation.ReflTransGen.trans (zigzag_symm h₁) (Relation.ReflTransGen.trans h₂ hZm))

theorem wall_zigzag_of_star_step [PerfectField k] (hT : StarSubdivisionPermissibleStep.{u} k) (hSub : PermissibleCenterOfSubDivisor.{u} k)
    (hSS : SncOfPrincipalOff.{u} k) : WallZigzagOfFanWithBoundary.{u} k := by
  have : Desingularization.PerfectBaseField k := ⟨inferInstance⟩
  exact wall_zigzag_of_toric_link k (toric_link_of_star_step k hT hSub) hSub hSS

end Desingularization.WeakFactorization.WallCrossing
