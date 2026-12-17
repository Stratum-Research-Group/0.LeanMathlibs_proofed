import Desingularization.WeakFactorization.MonomialFans.ModelComposition.ModelComposition
import Desingularization.SemistableReduction.LogChartAlgebra.GoodModelNormalizedBlowup
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.GoodLocusProperties
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.GoodLocusProperties
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalProperties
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
namespace Desingularization.WeakFactorization.ToroidalFans
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.WeakFactorization Desingularization.WeakFactorization.MonomialFans.ModelComposition

universe u

variable (k : Type u) [Field k]

theorem away_from_components [Desingularization.PerfectBaseField k] : CentersOffComponents.{u} k := by
  intro K _ _ Z D n
  have ssp : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have nvp : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k
  have cip : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties k := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k
  have icp : Desingularization.SemistableReduction.BirationalAlgebra.IntegralClosureProperties k := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms k
  have nbcd : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription k := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k
  have nbp : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupProperties k := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupProperties k
  have cep : Desingularization.SemistableReduction.BirationalAlgebra.ClosureExtensionProperties k := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.closureExtensionProperties k
  induction n with
  | zero =>
    intro Xs Cs hZ hD h0 _
    refine ⟨oneIdeal, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.isIdeal_oneIdeal Z,
      fun R _ _ => R.one_mem, ?_⟩
    have e : Xs (Fin.last 0) = Xs 0 := congrArg Xs (Fin.ext (by simp))
    rw [e, h0, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.normalizedBlowup_oneIdeal nbcd ssp hZ]
  | succ n ih =>
    intro Xs Cs hZ hD h0 hstep
    obtain ⟨J, hJ, hJ1, hJeq⟩ := ih (fun i => Xs i.castSucc) (fun i => Cs i.castSucc) hZ hD
      (by simpa [Fin.castSucc_zero] using h0)
      (fun i => by
        obtain ⟨a, b, c, e⟩ := hstep i.castSucc
        refine ⟨a, b, c, ?_⟩
        rw [← Fin.succ_castSucc]
        exact e)
    obtain ⟨hV, hC, hC1, hlast⟩ := hstep (Fin.last n)
    rw [hJeq] at hV hC hC1 hlast
    have hPJ := (cip.pull_idl hZ
      (Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.isOpenSubspace_self nvp hV)
      normalizedBlowup_over hJ).1
    obtain ⟨d₀, hd₀⟩ :=
      Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupComp.eventually_pull_closeUp_mulIdeal_powIdeal_eq
        ssp nbcd cip hZ hJ hC
    have heq :=
      Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupComp.normalizedBlowup_closeUp_mulIdeal_eq_iterated
        ssp nvp cip icp nbcd nbp cep hZ hJ hC hd₀ (d := d₀ + 1) le_rfl
    have hM := (cip.ops ((cip.ops hPJ hC).2.2.1 (d₀ + 1)) hC).1
    refine ⟨_, Desingularization.SemistableReduction.BirationalAlgebra.ClosureExtensionProperties.isIdealSheaf_closure
      ssp nvp hV hM Z, ?_, ?_⟩
    · intro R hR h1
      refine ⟨R.one_mem, fun R' hR' hle => ?_⟩
      have hloc := isLocal_of_mem_variety ssp nvp hV hR'
      have hsub : ∀ π, LogRegularModels.IsCoherentIdeal Z π →
          LogRegularModels.pullback Z π R ⊆ LogRegularModels.pullback Z π R' := fun π hπ =>
        Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IntegralUnitSeries.pullback_subset_of_le_of_dominates
          ssp nvp cip hZ hπ normalizedBlowup_over hle hloc hR' ⟨le_rfl, subset_rfl⟩
      have hD' : (1 : K) ∈ LogRegularModels.pullback Z D R' :=
        hsub D hD (by rw [cip.pull_self hZ hD hR]; exact h1)
      have hJ' : (1 : K) ∈ LogRegularModels.pullback Z J R' :=
        hsub J hJ (by rw [cip.pull_self hZ hJ hR]; exact hJ1 R hR h1)
      have hC' : (1 : K) ∈ Cs (Fin.last n) R' := hC1 R' hR' hD'
      apply Submodule.subset_span
      refine ⟨1, ?_, 1, hC', (one_mul 1).symm⟩
      have h := Submodule.pow_mem_pow (Submodule.span (↥R') (LogRegularModels.pullback Z J R'))
        (Submodule.subset_span hJ') (d₀ + 1)
      rw [one_pow] at h
      exact h
    · rw [← Fin.succ_last, hlast, heq]

theorem monomial_good [Desingularization.PerfectBaseField k] : GoodMonomials.{u} k := by
  intro K _ _ W D KK hW hD hreg hKK hmon
  have ssp : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have nvp : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k
  have cip : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties k := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k
  have nbcd : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription k := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k
  have mdu := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.monomialDivisorUnitTimesMonomial k
  have lbr := Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.logBlowupPointReparametrization k
  have hmon' : ∀ R ∈ W, LogRegularModels.IsMonomialIdeal (LogRegularModels.pullback W D) KK R := by
    intro R hR
    show KK R = _
    rw [monomials_pullback_eq cip hW hD hR]
    exact hmon R hR
  obtain ⟨-, -, hNV, hOver, hLR⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.isGoodModelOver_normalizedBlowup
      k ssp nvp cip nbcd mdu lbr K W D W KK (goodSet_self cip hW hD hreg) hKK hmon'
  exact ⟨hNV, (cip.pull_idl hW
    (Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.isOpenSubspace_self nvp hNV) hOver hD).1, hLR⟩

end Desingularization.WeakFactorization.ToroidalFans
