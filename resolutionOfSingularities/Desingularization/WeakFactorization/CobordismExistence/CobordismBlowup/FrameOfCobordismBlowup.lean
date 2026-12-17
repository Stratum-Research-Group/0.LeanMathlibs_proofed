import Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup.CoherenceAndInvariance
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParameters
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine

universe u

section
variable {k K L : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K] [Field L] [Algebra k L]
variable (F : GradedExtension k K L) {Y : _root_.Desingularization.LogRegularModels.Model k K} (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K)

theorem isNormalVariety_cobordismBlowup (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hI : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I) : _root_.Desingularization.LogRegularModels.IsNormalVariety (blowupOfProduct F.embedding F.gradingElement Y I) := by
  exact ((ChartProperties.normalizedBlowupChartDescription k).var (isVariety_product F hY) (gradedIdeal_isIdeal F hY hI)).1

theorem isInvariant_cobordismBlowup (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hI : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I) : F.grading.IsCoveredByInvariantCharts (blowupOfProduct F.embedding F.gradingElement Y I) := by
  exact ((ChartProperties.normalizedBlowupChartDescription k).var (isVariety_product F hY) (gradedIdeal_isIdeal F hY hI)).2.2.2 F.grading
    (product_invariantSpace F hY) (gradedIdeal_invariant F hY hI)

theorem mem_cobordismBlowup_of_one_mem_pullback (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hI : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I) {R : Subalgebra k L}
    (hR : R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (blowupOfProduct F.embedding F.gradingElement Y I) (twistedIdeal F.embedding F.gradingElement Y I))
    (h1 : (1 : L) ∈ _root_.Desingularization.LogRegularModels.pullback (blowupOfProduct F.embedding F.gradingElement Y I) (twistedIdeal F.embedding F.gradingElement Y I) R) :
    R ∈ blowupOfProduct F.embedding F.gradingElement Y I ∧ (1 : L) ∈ twistedIdeal F.embedding F.gradingElement Y I R := by
  have hB := isNormalVariety_cobordismBlowup F I hY hI
  have hT := isCoherentIdeal_exceptionalIdeal F I hY hI
  obtain ⟨hRl, R₀, hR₀, -, -, -, -, hdom⟩ := mem_normalizedBlowup_spec hR
  have hle : R₀ ≤ R := (show R₀ ≤ R ∧ _ from hdom).1
  have hpull := (ChartProperties.idealSheafAxioms k).pull_at (J := twistedIdeal F.embedding F.gradingElement Y I) hB hR₀ hRl hdom
  obtain ⟨hTsub, hTspan, -⟩ := (ChartProperties.idealSheafAxioms k).at_pt (isOpenIn_self hB) hT hR₀
  have h1R₀ : (1 : L) ∈ twistedIdeal F.embedding F.gradingElement Y I R₀ := by
    by_contra hne
    have hsub : twistedIdeal F.embedding F.gradingElement Y I R₀ ⊆ _root_.Desingularization.LogRegularModels.nonUnits R := by
      intro f hf
      refine And.intro (hle (hTsub hf)) (fun hu => hne ?_)
      exact NormalizedBlowupModelProperties.one_mem_of_mem_of_isUnitIn hTspan hf (isUnitIn_of_dominates hdom (hTsub hf) hu)
    rw [hpull] at h1
    have h2 := spanIn_mono (R := R) hsub h1
    rw [(ChartProperties.subalgebraSpectrumProperties k).nonU_add hRl] at h2
    exact (show (1 : L) ∈ R ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R 1 from h2).2
      (And.intro R.one_mem (And.intro one_ne_zero (by rw [inv_one]; exact R.one_mem)))
  have hR₀nb : R₀ ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (blowupOfProduct F.embedding F.gradingElement Y I) (twistedIdeal F.embedding F.gradingElement Y I) := by
    rw [(ChartProperties.normalizedBlowupChartDescription k).of_princ hB hT hR₀]
    exact Exists.intro 1 (exceptionalIdeal_eq_spanIn_one F I h1R₀)
  have hvar := ((ChartProperties.normalizedBlowupChartDescription k).var hB hT).1
  have hself : _root_.Desingularization.LogRegularModels.Dominates R R := And.intro le_rfl subset_rfl
  have heq : R = R₀ := (ChartProperties.normalVarietyProperties k).dom_eq hvar hR hR₀nb hRl hself hdom
  rw [heq]
  exact ⟨hR₀, h1R₀⟩

end

private theorem isLogRegular_of_isRegularLocalRing_of_one_mem {k E : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field E] [Algebra k E]
    (π : _root_.Desingularization.LogRegularModels.IdealSheaf k E) {R : Subalgebra k E} (hP : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R)
    (hR : IsRegularLocalRing R) (h1 : (1 : E) ∈ π R) : _root_.Desingularization.LogRegularModels.IsLogRegular π R := by
  have := hR
  have : PerfectField k := Desingularization.PerfectBaseField.perfect
  obtain ⟨s, hcard, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (IsNoetherian.noetherian (IsLocalRing.maximalIdeal R))
  let z : Fin s.card → R := fun i => (s.equivFin.symm i : R)
  have hrange : Set.range z = (s : Set R) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (s.equivFin.symm i).2
    · intro hx
      exact ⟨s.equivFin ⟨x, hx⟩, by simp [z]⟩
  have hz : Ideal.span (Set.range z) = IsLocalRing.maximalIdeal R := by
    rw [hrange]
    exact hspan
  have hdim : ringKrullDim R = (s.card : WithBot ℕ∞) := by
    rw [hcard]
    exact IsRegularLocalRing.spanFinrank_maximalIdeal.symm
  have hrad : _root_.Desingularization.LogRegularModels.radical R (π R) = _root_.Desingularization.LogRegularModels.radical R {((∏ i ∈ (∅ : Finset (Fin s.card)), z i : R) : E)} := by
    simp only [Finset.prod_empty, OneMemClass.coe_one]
    rw [Desingularization.SemistableReduction.SchemeModels.RegularParameters.rad_eq_of_one_mem h1,
      Desingularization.SemistableReduction.SchemeModels.RegularParameters.rad_eq_of_one_mem (Set.mem_singleton 1)]
  obtain ⟨C, -⟩ := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity.snc_of_span_eq_maximalIdeal
    (Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k)
    (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.dimensionFormulaAtPoint k)
    π R hP z ∅ hz hdim hrad
  exact ⟨C⟩

theorem cobordismBlowupFrame_of_charP (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] : TwistedFrameProperties k := by
  intro K L _ _ _ _ F Y I hY hYr hI hX F0 hX0 hG0 hπ0
  have hB := isNormalVariety_cobordismBlowup F I hY hI
  have hT := isCoherentIdeal_exceptionalIdeal F I hY hI
  have hTinv := isInvariantIdeal_exceptionalIdeal F I hY hI
  have hD := (ChartProperties.normalizedBlowupChartDescription k).var hB hT
  have hvar := hD.1
  have hinv := hD.2.2.2 F.grading (isInvariant_cobordismBlowup F I hY hI) hTinv
  have hCI := ChartProperties.idealSheafAxioms k
  have hP := hCI.pull_idl hB (isOpenIn_self hvar) hD.2.1.1 hT
  have hprod := isVariety_product F hY
  have hBLO := ((ChartProperties.normalizedBlowupChartDescription k).var hprod (gradedIdeal_isIdeal F hY hI)).2.1.1
  have hcos := isCosupportedIn_exceptionalIdeal F I hY hI
  refine ⟨?_, fun R' h => one_mem_exceptionalIdeal_iff F I hY h,
    fun R₂ h₂ R' hl' hd hO => inCobordismOpen_of_dominates F I hY h₂ hl' hd hO,
    fun R h h1 => isRegularLocalRing_of_one_mem_exceptionalIdeal F I hY hYr hI hX h h1, ?_⟩
  · unfold _root_.Desingularization.LogRegularModels.TorusInvariantPair.IsAdmissibleIdeal
    refine ⟨hT, ?_, ?_⟩
    · rw [hG0]
      exact hTinv
    · rw [hX0, hπ0]
      exact hcos
  · refine ⟨⟨_root_.Desingularization.LogRegularModels.normalizedBlowup (blowupOfProduct F.embedding F.gradingElement Y I) (twistedIdeal F.embedding F.gradingElement Y I),
      F.grading, _root_.Desingularization.LogRegularModels.pullback (blowupOfProduct F.embedding F.gradingElement Y I) (twistedIdeal F.embedding F.gradingElement Y I),
      hvar, hinv, hP.1, hP.2.2 F.grading (isInvariant_cobordismBlowup F I hY hI) hinv hTinv, ?_⟩, ?_, rfl, rfl, rfl, ?_⟩
    · intro R hR h1
      obtain ⟨hRB, h1T⟩ := mem_cobordismBlowup_of_one_mem_pullback F I hY hI hR h1
      exact isLogRegular_of_isRegularLocalRing_of_one_mem _
        (NormalizedBlowupModelProperties.isPoint_of_mem_variety hvar hR)
        (isRegularLocalRing_of_one_mem_exceptionalIdeal F I hY hYr hI hX hRB h1T) h1
    · intro R hR
      exact hD.2.2.1 R hR
    · intro R hR
      rw [hX0, hπ0]
      have h := hP.2.1 _ hcos R hR
      obtain ⟨R₁, hR₁, hdom₁⟩ := hD.2.1.1 R hR
      rwa [hCI.pull_pull hprod hB hBLO (mem_normalizedBlowup_spec hR).1 ⟨R₁, hR₁, hdom₁⟩] at h

end Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup
