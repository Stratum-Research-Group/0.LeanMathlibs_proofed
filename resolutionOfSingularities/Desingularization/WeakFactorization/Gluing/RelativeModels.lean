import Desingularization.WeakFactorization.Gluing.GluingConditions
import Desingularization.WeakFactorization.MonomialFans.ModelComposition.ModelComposition
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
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
namespace Desingularization.WeakFactorization.Gluing
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isLocal_of_mem_variety (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {V : _root_.Desingularization.LogRegularModels.Model k K} (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety V) {R : Subalgebra k K} (hR : R ∈ V) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := by
  obtain ⟨⟨s, -, -, -, rfl⟩, -⟩ := hV
  obtain ⟨A, -, hRA⟩ := Set.mem_iUnion₂.1 hR
  exact (hB.spec_iff.1 hRA).1

theorem subset_of_over_of_over (hVT : Desingularization.SemistableReduction.BirationalAlgebra.ValuativeCriterion k) (hPF : Desingularization.SemistableReduction.BirationalAlgebra.SeminormPointProperties k) {A B : _root_.Desingularization.LogRegularModels.Model k K} (hA : _root_.Desingularization.LogRegularModels.IsNormalVariety A)
    (hAB : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver A B) (hBA : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver B A) : A ⊆ B := by
  intro R hR
  obtain ⟨R₁, hR₁, hle₁, hnu₁⟩ := hAB R hR
  obtain ⟨R₂, hR₂, hle₂, hnu₂⟩ := hBA R₁ hR₁
  have hB := subalgebraSpectrumProperties k
  have hN := normalVarietyProperties_of_gradingProperties k hB
    (gradingProperties_of_subalgebraSpectrumProperties k hB)
  have hRR : _root_.Desingularization.LogRegularModels.Dominates R R := by
    unfold _root_.Desingularization.LogRegularModels.Dominates
    exact ⟨le_rfl, subset_rfl⟩
  have hRR₂ : _root_.Desingularization.LogRegularModels.Dominates R R₂ := by
    unfold _root_.Desingularization.LogRegularModels.Dominates
    exact ⟨hle₂.trans hle₁, hnu₂.trans hnu₁⟩
  have h : R = R₂ := hN.dom_eq hA hR hR₂ (isLocal_of_mem_variety hB hA hR) hRR hRR₂
  have h₁ : R₁ = R := le_antisymm hle₁ (by rw [h]; exact hle₂)
  rw [← h₁]
  exact hR₁

end

theorem one_mem_pull_pull_of_one_mem_pull : PullbackPullbackUnit'.{u} := by
  unfold PullbackPullbackUnit'
  intro k K _ _ _ _ W Wo V J R hW _ hWo hWoW hV hR hRWo h1
  have hB := subalgebraSpectrumProperties k
  have hG := gradingProperties_of_subalgebraSpectrumProperties k hB
  have hC := coherentIdealProperties_of_normalVarietyProperties hB hG
    (normalVarietyProperties_of_gradingProperties k hB hG)
  rw [hC.pull_pull hW hWo hWoW (isLocal_of_mem_variety hB hV hR) hRWo]
  exact h1

theorem isIdeal_pull_of_over : PullbackIdealOnVariety.{u} := by
  unfold PullbackIdealOnVariety
  intro k K _ _ _ _ Z V J hZ hJ hV hVZ
  have hB := subalgebraSpectrumProperties k
  have hG := gradingProperties_of_subalgebraSpectrumProperties k hB
  have hC := coherentIdealProperties_of_normalVarietyProperties hB hG
    (normalVarietyProperties_of_gradingProperties k hB hG)
  exact ImageLattices.isIdealSheaf_pullback hC hZ hV hVZ hJ

private theorem one_mem_of_one_mem_spanIn_of_dominates {k K : Type u} [Field k] [Field K]
    [Algebra k K] (hB : SubalgebraSpectrumProperties k) {Z : _root_.Desingularization.LogRegularModels.Model k K}
    (hZ : _root_.Desingularization.LogRegularModels.IsNormalVariety Z)
    {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (hD : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Z D) {R R₀ : Subalgebra k K}
    (hR₀ : R₀ ∈ Z) (hRl : IsLocalSubalgebra R) (hd : _root_.Desingularization.LogRegularModels.Dominates R R₀)
    (h1 : (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R (D R₀)) : (1 : K) ∈ D R₀ := by
  by_contra hne
  have hsub : D R₀ ⊆ _root_.Desingularization.LogRegularModels.nonUnits R₀ := by
    intro x hx
    show x ∈ R₀ ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R₀ x
    refine ⟨SemistableReduction.SchemeModels.ValuationCenters.idl_subset hZ hD hR₀ hx, ?_⟩
    rintro ⟨-, hx0, hxinv⟩
    apply hne
    rw [← SemistableReduction.SchemeModels.ValuationCenters.spanIn_idl_eq hZ hD hR₀]
    have hmem : ((⟨x⁻¹, hxinv⟩ : R₀) • x) ∈ Submodule.span R₀ (D R₀) :=
      Submodule.smul_mem _ _ (Submodule.subset_span hx)
    rw [Subalgebra.smul_def, smul_eq_mul, inv_mul_cancel₀ hx0] at hmem
    exact hmem
  obtain ⟨-, hdn⟩ := hd
  have hspan : _root_.Desingularization.LogRegularModels.spanIn R (D R₀) ⊆
      _root_.Desingularization.LogRegularModels.nonUnits R := by
    rw [← hB.nonU_add hRl]
    exact SetLike.coe_subset_coe.2 (Submodule.span_mono (hsub.trans hdn))
  obtain ⟨h1R, hnu⟩ := hspan h1
  exact hnu (show (1 : K) ∈ R ∧ (1 : K) ≠ 0 ∧ (1 : K)⁻¹ ∈ R from ⟨h1R, one_ne_zero, by rwa [inv_one]⟩)

theorem relative_model_of_over : RelativeModelIsVariety.{u} := by
  unfold RelativeModelIsVariety
  intro k K _ _ _ _ Z W' DZ J₁ DW hZ hDZ hJ₁ hBl hW' hW'Z hBlW' h3 h4
  haveI : PerfectBaseField k := ⟨inferInstance⟩
  have hB := subalgebraSpectrumProperties k
  have hG := gradingProperties_of_subalgebraSpectrumProperties k hB
  have hN := normalVarietyProperties_of_gradingProperties k hB hG
  have hC := coherentIdealProperties_of_normalVarietyProperties hB hG hN
  have hNB : NormalizedBlowupProperties k := ChartProperties.normalizedBlowupProperties k
  have hNF : NormalizationFinite k := ChartProperties.normalizationFinite k
  have hNI : NormalizationInvariant k := ChartProperties.normalizationInvariant k
  have hJ' := ImageLattices.isIdealSheaf_pullback hC hZ hW' hW'Z hJ₁
  refine ⟨hJ', ?_, ?_⟩
  · intro R hR h1
    have hRl := isLocal_of_mem_variety hB hW' hR
    obtain ⟨R₀, hR₀, hd⟩ := hW'Z R hR
    have h1' := h4 R hR h1
    rw [hC.pull_at hZ hR₀ hRl hd] at h1'
    rw [hC.pull_at hZ hR₀ hRl hd]
    exact Submodule.subset_span
      (h3 R₀ hR₀ (one_mem_of_one_mem_spanIn_of_dominates hB hZ hDZ hR₀ hRl hd h1'))
  · obtain ⟨hV', -, hP', -⟩ :=
      NormalizedBlowupChartDescription.isNormalVariety_normalizedBlowup hB hN hC hNF hNI hG hW' hJ'
    obtain ⟨-, -, hP, -⟩ :=
      NormalizedBlowupChartDescription.isNormalVariety_normalizedBlowup hB hN hC hNF hNI hG hZ hJ₁
    have hover : ∀ {W : _root_.Desingularization.LogRegularModels.Model k K}
        {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K},
        LiesOver (_root_.Desingularization.LogRegularModels.normalizedBlowup W J) W := by
      intro W J R hR
      obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hR
      exact ⟨R₀, hR₀, hd⟩
    have hpt : ∀ {X : _root_.Desingularization.LogRegularModels.Model k K},
        _root_.Desingularization.LogRegularModels.IsNormalVariety X → ∀ R ∈ X, IsPoint R := by
      intro X hX R hR
      obtain ⟨A, hA, hRA, -⟩ := hN.pt hX hR
      unfold IsPoint
      exact ⟨A, hA, hRA⟩
    refine hN.eq_of_over hV' hBl ?_ ?_
    · refine (hNB.over_iff hZ hJ₁ (hpt hV') (MonomialFans.ModelComposition.over_trans hover hW'Z)).1 ?_
      intro R hR
      obtain ⟨g, hg⟩ := hP' R hR
      unfold IsPrincipalAt
      exact ⟨g, (hC.pull_pull hZ hW' hW'Z (isLocal_of_mem_variety hB hV' hR) (hover R hR)).symm.trans hg⟩
    · refine (hNB.over_iff hW' hJ' (hpt hBl) hBlW').1 ?_
      intro R hR
      obtain ⟨g, hg⟩ := hP R hR
      unfold IsPrincipalAt
      exact ⟨g, (hC.pull_pull hZ hW' hW'Z (isLocal_of_mem_variety hB hBl hR) (hBlW' R hR)).trans hg⟩

end Desingularization.WeakFactorization.Gluing
