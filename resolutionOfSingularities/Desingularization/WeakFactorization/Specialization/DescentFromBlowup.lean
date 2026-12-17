import Desingularization.WeakFactorization.Specialization.ParameterConditions
import Desingularization.WeakFactorization.Principalization.PermissibleBlowup
import Desingularization.WeakFactorization.MonomialTowers.PrincipalBoundaryChange.LogCoordinates
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartProperties
import Desingularization.SemistableReduction.LogChartAlgebra.TrivialLogBlowup
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParameters
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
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
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Specialization
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.SemistableReduction.BirationalAlgebra

universe u

def PrincipalSncOfSupportedInSnc (k : Type u) [Field k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (D' : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (t : K)
  (R : Subalgebra k K), Desingularization.SemistableReduction.SingularLocusIdeals.IsEssentiallyFiniteType R → _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings D' R → t ∈ R → t ≠ 0 → D' R ⊆ _root_.Desingularization.LogRegularModels.radical R {t} → _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (parameterIdeal t) R

section
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem principalSnc_of_supported_in_snc : PrincipalSncOfSupportedInSnc k := by
  intro K _ _ D' t R hR hD' ht ht0 hsub
  obtain ⟨C, hC⟩ := hD'
  obtain ⟨C', hC', -⟩ :=
    MonomialTowers.PrincipalBoundaryChange.exists_logCoord_of_principal_boundary
      (DR := parameterIdeal t R) C hC hR rfl ht ht0 hsub
  exact ⟨C', hC'⟩

variable {k}
variable {K : Type u} [Field K] [Algebra k K]

theorem essentialPoint_of_mem_variety {W : _root_.Desingularization.LogRegularModels.Model k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) : Desingularization.SemistableReduction.SingularLocusIdeals.IsEssentiallyFiniteType R := by
  obtain ⟨⟨s, -, -, hs, hWs⟩, -⟩ := hW
  rw [hWs, Set.mem_iUnion₂] at hR
  obtain ⟨A, hA, hRA⟩ := hR
  obtain ⟨hfg, hfrac, -⟩ := hs A hA
  exact ⟨A, hfg, hfrac, hRA⟩

theorem isIdealSheaf_parameterIdeal {V : _root_.Desingularization.LogRegularModels.Model k K} {t : K} {A₀ : Subalgebra k K} (hS : ParameterSetting V t A₀) : _root_.Desingularization.LogRegularModels.IsCoherentIdeal V (parameterIdeal t) := by
  obtain ⟨-, -, -, hA₀, htA, ht0⟩ := hS
  intro A _ hAV
  refine ⟨{t}, Set.finite_singleton t, ?_, ⟨t, Set.mem_singleton t, ht0⟩, fun R _ => rfl⟩
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  exact Localizations.mem_iff_forall_mem_spec.mpr fun R hR => hA₀ R (hAV hR) htA

theorem exists_dominated_of_mem_blowup {W : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R' : Subalgebra k K} (h : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W J) :
    ∃ R ∈ W, _root_.Desingularization.LogRegularModels.Dominates R' R := by
  obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := h
  exact ⟨R, hR, hd⟩

theorem mem_span_singleton_of_le {R R' : Subalgebra k K} (hle : R ≤ R') {t x : K} (hx : x ∈ _root_.Desingularization.LogRegularModels.spanIn R {t}) :
    x ∈ _root_.Desingularization.LogRegularModels.spanIn R' {t} := by
  rw [_root_.Desingularization.LogRegularModels.spanIn.eq_1, SetLike.mem_coe,
    Submodule.mem_span_singleton] at hx ⊢
  obtain ⟨a, rfl⟩ := hx
  exact ⟨⟨a, hle a.2⟩, rfl⟩

theorem pullback_mul_parameterIdeal_subset {V : _root_.Desingularization.LogRegularModels.Model k K} {t : K} {C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hC : ∀ R ∈ V, C R ⊆ R) {R' : Subalgebra k K} :
    _root_.Desingularization.LogRegularModels.pullback V (Desingularization.SemistableReduction.BallPresentations.mulIdeal (parameterIdeal t) C) R' ⊆ _root_.Desingularization.LogRegularModels.spanIn R' {t} := by
  rw [_root_.Desingularization.LogRegularModels.pullback.eq_1,
    _root_.Desingularization.LogRegularModels.spanIn.eq_1]
  intro x hx
  rw [SetLike.mem_coe] at hx
  refine (Submodule.span_le.mpr ?_) hx
  rintro f ⟨R, hR, hd, hf⟩
  obtain ⟨hle, -⟩ := hd
  apply mem_span_singleton_of_le hle
  rw [mulIdeal.eq_1, _root_.Desingularization.LogRegularModels.spanIn.eq_1, SetLike.mem_coe] at hf
  rw [_root_.Desingularization.LogRegularModels.spanIn.eq_1]
  refine (Submodule.span_le.mpr ?_) hf
  rintro g ⟨a, ha, b, hb, rfl⟩
  rw [parameterIdeal.eq_1, _root_.Desingularization.LogRegularModels.spanIn.eq_1, SetLike.mem_coe,
    Submodule.mem_span_singleton] at ha
  obtain ⟨c, rfl⟩ := ha
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  refine ⟨c * ⟨b, hC R hR hb⟩, ?_⟩
  simp only [Subalgebra.smul_def, Subalgebra.coe_mul]
  ring

end

private theorem mem_radical_of_mem_spanIn {k K : Type u} [Field k] [Field K] [Algebra k K]
    {R : Subalgebra k K} {t x : K} (ht : t ∈ R)
    (hx : x ∈ _root_.Desingularization.LogRegularModels.spanIn R {t}) :
    x ∈ _root_.Desingularization.LogRegularModels.radical R {t} := by
  rw [_root_.Desingularization.LogRegularModels.radical.eq_1, Set.mem_ofPred_eq]
  refine ⟨?_, 1, by rwa [pow_one]⟩
  rw [_root_.Desingularization.LogRegularModels.spanIn.eq_1, SetLike.mem_coe,
    Submodule.mem_span_singleton] at hx
  obtain ⟨a, rfl⟩ := hx
  rw [Subalgebra.smul_def]
  exact R.mul_mem a.2 ht

theorem parameterSetting_blowup_permissible (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : ParameterSettingBlowup (k := k) := by
  intro K _ _ V t A₀ C hS hP
  have hS' := hS
  obtain ⟨hV, -, hsnc, hA₀, htA, ht0⟩ := hS
  have hSnc : MonomialTowers.SncSpace V (parameterIdeal t) :=
    ⟨hV, isIdealSheaf_parameterIdeal hS', fun R _ => ⟨t, rfl⟩, hsnc⟩
  obtain ⟨⟨hV', -, -, hsnc'⟩, -⟩ :=
    Principalization.permissible_blowup k K V (parameterIdeal t) C hSnc hP
  obtain ⟨⟨-, hCR⟩, -⟩ := hP
  have hCsub : ∀ R ∈ V, C R ⊆ (R : Set K) := fun R hR => (hCR R hR).1
  have hA' : ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup V C, A₀ ≤ R' := by
    intro R' hR'
    obtain ⟨R, hR, hd⟩ := exists_dominated_of_mem_blowup hR'
    obtain ⟨hle, -⟩ := hd
    exact (hA₀ R hR).trans hle
  refine ⟨hV', ?_, ?_, hA', htA, ht0⟩
  · intro R' hR'
    haveI := Desingularization.SemistableReduction.SchemeModels.RegularParameters.isLocalRing_of_mem hV' hR'
    exact ((LogCharts.LogChartProperties.sncIffRegularParameters k K _ R'
      (NormalizedBlowupModelProperties.isPoint_of_mem_variety hV' hR')).mp (hsnc' R' hR')).1
  · intro R' hR'
    have htR' : t ∈ R' := hA' R' hR' htA
    refine principalSnc_of_supported_in_snc k K _ t R' (essentialPoint_of_mem_variety hV' hR')
      (hsnc' R' hR') htR' ht0 ?_
    intro x hx
    exact mem_radical_of_mem_spanIn htR' (pullback_mul_parameterIdeal_subset hCsub hx)

theorem parameterSetting_descends_from_blowup (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : ParameterSettingDescends k := by
  intro K _ _ Y π V t A₀ C hY hM hReg hP hB
  obtain ⟨hYv, -, -, hA₀, htA, ht0⟩ := hY
  obtain ⟨J, hJ, -, rfl⟩ := hM
  have hVv := (NormalizedBlowupChartDescription.isNormalVariety_normalizedBlowup
    (subalgebraSpectrumProperties k) (ChartProperties.normalVarietyProperties k)
    (ChartProperties.idealSheafAxioms k) (normalizationFinite (k := k))
    (ChartProperties.normalizationInvariant k) (ChartProperties.gradingProperties k) hYv hJ).1
  obtain ⟨-, -, hsncB, -, -, -⟩ := hB
  obtain ⟨⟨hCcoh, -⟩, hPC⟩ := hP
  refine ⟨hVv, hReg, ?_, ?_, htA, ht0⟩
  · intro R hR
    by_cases h1 : (1 : K) ∈ C R
    · exact hsncB R (ToricResolution.PrincipalMonomialIdeals.mem_normalizedBlowup_of_one_mem
        (ChartProperties.normalizedBlowupChartDescription k) hVv hCcoh hR h1)
    · obtain ⟨Cd, hCd, -⟩ := hPC R hR h1
      exact ⟨Cd, hCd⟩
  · intro R hR
    obtain ⟨R₀, hR₀, hd⟩ := exists_dominated_of_mem_blowup hR
    obtain ⟨hle, -⟩ := hd
    exact (hA₀ R₀ hR₀).trans hle

end Desingularization.WeakFactorization.Specialization
