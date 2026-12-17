import Desingularization.WeakFactorization.SchemeModels.SncSubdivision
import Desingularization.WeakFactorization.LogChartChanges.PermissibleBlowupSnc
import Desingularization.WeakFactorization.MonomialTowers.Towers
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalProperties
import Desingularization.SemistableReduction.SeriesFamilies.LaurentMonomial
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
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.SchemeModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization Desingularization.WeakFactorization.MonomialTowers Desingularization.SemistableReduction.SingularLocusIdeals

universe u

def ZigzagStepSnc : Prop :=
  ∀ (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (K : Type u) [Field K] [Algebra k K] (Y : _root_.Desingularization.LogRegularModels.Model k K) (π D₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K)
    (X X' : _root_.Desingularization.LogRegularModels.Model k K), _root_.Desingularization.LogRegularModels.IsNormalVariety Y → IsRegularSpace Y → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y π → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y D₂ → (∀ R ∈ Y, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt D₂ R) →
    ZigzagStepWithBoundary Y π D₂ X X' → ((∀ R ∈ X, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback Y D₂) R) ↔ (∀ R ∈ X', _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback Y D₂) R))

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

theorem mem_blowup_of_one_mem {X : _root_.Desingularization.LogRegularModels.Model k K} {C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) (hC : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X C) {R : Subalgebra k K}
    (hR : R ∈ X) (h1 : (1 : K) ∈ C R) : R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X C := by
  have hB := ChartProperties.subalgebraSpectrumProperties k
  have hV := ChartProperties.normalVarietyProperties k
  have hND := ChartProperties.normalizedBlowupChartDescription k
  refine (hND.of_princ hX hC hR).2 ⟨1, ?_⟩
  obtain ⟨A, hA, hRA, hAX⟩ := hV.pt hX hR
  obtain ⟨S, -, hSA, -, hCS⟩ := hC A hA hAX
  have hAR : A ≤ R := (hB.spec_iff.1 hRA).2.1
  rw [hCS R hRA] at h1 ⊢
  apply Set.Subset.antisymm
  · have hle : Submodule.span R S ≤ Submodule.span R {(1 : K)} :=
      Submodule.span_le.2 fun s hs => Submodule.mem_span_singleton.2 ⟨⟨s, hAR (hSA hs)⟩, by simp [Algebra.smul_def]⟩
    exact hle
  · have hle : Submodule.span R {(1 : K)} ≤ Submodule.span R S :=
      Submodule.span_le.2 (Set.singleton_subset_iff.2 h1)
    exact hle

private theorem pullback_eq_span_of_dominates {Y : _root_.Desingularization.LogRegularModels.Model k K} {D₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hD : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y D₂)
    (hpr : ∀ R ∈ Y, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt D₂ R) {S R₀ : Subalgebra k K} (hR₀ : R₀ ∈ Y)
    (hS : IsLocalSubalgebra S) (hSR : _root_.Desingularization.LogRegularModels.Dominates S R₀) :
    ∃ g ∈ S, g ≠ 0 ∧ _root_.Desingularization.LogRegularModels.pullback Y D₂ S = _root_.Desingularization.LogRegularModels.spanIn S {g} := by
  have hI := ChartProperties.idealSheafAxioms k
  obtain ⟨g, hg⟩ := hpr R₀ hR₀
  obtain ⟨hsub, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ :=
    hI.at_pt (MonomialTowers.TowerComposition.isOpenSubspace_self hY) hD hR₀
  have hgD : g ∈ D₂ R₀ := by
    rw [hg]; exact Submodule.subset_span (Set.mem_singleton g)
  refine ⟨g, hSR.1 (hsub hgD), ?_, ?_⟩
  · rintro rfl
    have hfD : f ∈ D₂ R₀ := by
      rw [hT]; exact Submodule.subset_span hfT
    rw [hg] at hfD
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hfD
    exact hf0 (by rw [← ha]; simp)
  · rw [hI.pull_at hY hR₀ hS hSR, hg, MonomialTowers.PrincipalBoundaryChange.span_span_of_le hSR.1]

theorem snc_iff_snc_blowup_of_permissible {Y X : _root_.Desingularization.LogRegularModels.Model k K} {D₂ C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hD : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y D₂)
    (hpr : ∀ R ∈ Y, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt D₂ R) (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) (hXY : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver X Y)
    (hC : IsPermissibleCenter X (_root_.Desingularization.LogRegularModels.pullback Y D₂) C) :
    (∀ R ∈ X, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback Y D₂) R) ↔ (∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X C, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback Y D₂) R) := by
  have hV := ChartProperties.normalVarietyProperties k
  have hI := ChartProperties.idealSheafAxioms k
  have hND := ChartProperties.normalizedBlowupChartDescription k
  have hSL := MonomialTowers.PrincipalBoundaryChange.snc_criterion_field (k := k)
  have hCcoh : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X C := hC.1.1
  constructor
  · intro hsnc R' hR'
    have hDX : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X (_root_.Desingularization.LogRegularModels.pullback Y D₂) :=
      (hI.pull_idl hY (MonomialTowers.TowerComposition.isOpenSubspace_self hX) hXY hD).1
    have hprX : ∀ R ∈ X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback Y D₂) R := by
      intro R hR
      obtain ⟨R₀, hR₀, hRR₀⟩ := hXY R hR
      obtain ⟨g, -, -, hg⟩ := pullback_eq_span_of_dominates hY hD hpr hR₀
        (MonomialTowers.TowerComposition.isLocal_of_mem hX hR) hRR₀
      exact ⟨g, hg⟩
    have hS : MonomialTowers.SncSpace X (_root_.Desingularization.LogRegularModels.pullback Y D₂) := ⟨hX, hDX, hprX, hsnc⟩
    have hT := (LogChartChanges.snc_normalizedBlowup_of_permissible k K X _ C hS hC).1
    obtain ⟨hR'loc, R, hRX, hR'R⟩ := MonomialTowers.TowerComposition.isLocal_and_dominates_of_mem_normalizedBlowup hR'
    obtain ⟨R₀, hR₀Y, hRR₀⟩ := hXY R hRX
    obtain ⟨g, hgR', hg0, hDR'⟩ := pullback_eq_span_of_dominates hY hD hpr hR₀Y hR'loc
      (MonomialTowers.TowerComposition.dominates_trans hR'R hRR₀)
    obtain ⟨Cd, hCd⟩ := hT.snc R' hR'
    obtain ⟨A, hA, hR'A, -⟩ := hV.pt (hND.var hX hCcoh).1 hR'
    have hess : IsEssentiallyFiniteType R' := ⟨A, hA.1, hA.2.1, hR'A⟩
    have hspan : _root_.Desingularization.LogRegularModels.spanIn R' {g} ⊆ R' :=
      MonomialTowers.TowerComposition.spanIn_subset R' (Set.singleton_subset_iff.2 hgR')
    have hTsub : _root_.Desingularization.LogRegularModels.pullback X
        (Desingularization.SemistableReduction.BallPresentations.mulIdeal (_root_.Desingularization.LogRegularModels.pullback Y D₂) C) R' ⊆
        _root_.Desingularization.LogRegularModels.radical R' {g} := by
      have hops := (hI.pull_ops hX hR'loc ⟨R, hRX, hR'R⟩ (I := _root_.Desingularization.LogRegularModels.pullback Y D₂) (J := C)).1
      have hpp := hI.pull_pull hY hX hXY hR'loc ⟨R, hRX, hR'R⟩ (J := D₂)
      have hCsub := MonomialTowers.TowerComposition.pullback_subset hX hCcoh R'
      have hle : _root_.Desingularization.LogRegularModels.pullback X
          (Desingularization.SemistableReduction.BallPresentations.mulIdeal (_root_.Desingularization.LogRegularModels.pullback Y D₂) C) R' ⊆
          _root_.Desingularization.LogRegularModels.spanIn R' {g} := by
        rw [hops]
        have hle' : Submodule.span R' {f | ∃ a ∈ _root_.Desingularization.LogRegularModels.pullback X (_root_.Desingularization.LogRegularModels.pullback Y D₂) R',
            ∃ b ∈ _root_.Desingularization.LogRegularModels.pullback X C R', f = a * b} ≤ Submodule.span R' {g} := by
          refine Submodule.span_le.2 ?_
          rintro f ⟨a, ha, b, hb, rfl⟩
          rw [hpp, hDR'] at ha
          have := Submodule.smul_mem (Submodule.span R' {g}) (⟨b, hCsub hb⟩ : R') ha
          simpa [Algebra.smul_def, mul_comm] using this
        exact hle'
      intro f hf
      exact ⟨hspan (hle hf), 1, by simpa using hle hf⟩
    obtain ⟨a, hunit⟩ := hSL.mono Cd hess hCd g hgR' hg0 hTsub
    have he : ∀ i, ((Cd.e i : Kˣ) : K) ∈ R' := fun i => ((hSL.mem Cd hess hCd).1 i).1
    refine snc_subdivision R' _ _ Cd hCd ?_ ⟨Finset.univ.filter (fun i => a i ≠ 0), ?_⟩
    · rw [hDR']; exact hspan
    · have hrad : _root_.Desingularization.LogRegularModels.radical R' (_root_.Desingularization.LogRegularModels.spanIn R' {g}) =
          _root_.Desingularization.LogRegularModels.radical R' {g} := by
        simp only [_root_.Desingularization.LogRegularModels.radical, _root_.Desingularization.LogRegularModels.spanIn, Submodule.span_eq]
      rw [hDR', hrad, MonomialTowers.PrincipalBoundaryChange.radical_eq_of_isUnit_div hgR' hunit,
        MonomialTowers.PrincipalBoundaryChange.radical_monomial_eq_radical_support Cd.e he a]
  · intro hsnc R hR
    by_cases h1 : (1 : K) ∈ C R
    · exact hsnc R (mem_blowup_of_one_mem hX hCcoh hR h1)
    · obtain ⟨Cd, hCd, -⟩ := hC.2 R hR h1
      exact ⟨Cd, hCd⟩

theorem isVariety_and_over_of_isModel {Y X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hM : IsModel Y π X) :
    _root_.Desingularization.LogRegularModels.IsNormalVariety X ∧ Desingularization.SemistableReduction.BirationalAlgebra.LiesOver X Y := by
  obtain ⟨J, hJ, -, rfl⟩ := hM
  have h := (ChartProperties.normalizedBlowupChartDescription k).var hY hJ
  exact ⟨h.1, h.2.1.1⟩

theorem zigzag_step_snc : ZigzagStepSnc.{u} := by
  intro k _ _ K _ _ Y π D₂ X X' hY _ _ hD hpr hZ
  obtain ⟨hMX, hMX', -, -, hstep⟩ := hZ
  obtain ⟨hXv, hXY⟩ := isVariety_and_over_of_isModel hY hMX
  obtain ⟨hX'v, hX'Y⟩ := isVariety_and_over_of_isModel hY hMX'
  rcases hstep with ⟨C, hC, -, rfl⟩ | ⟨C, hC, -, rfl⟩
  · exact snc_iff_snc_blowup_of_permissible hY hD hpr hXv hXY hC
  · exact (snc_iff_snc_blowup_of_permissible hY hD hpr hX'v hX'Y hC).symm

end Desingularization.WeakFactorization.SchemeModels
