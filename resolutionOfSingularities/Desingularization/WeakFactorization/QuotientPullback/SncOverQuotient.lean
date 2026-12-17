import Desingularization.WeakFactorization.QuotientPullback.SncAtEndsProperty
import Desingularization.WeakFactorization.QuotientPullback.SncTransfer.ChartsOverPoints
import Desingularization.WeakFactorization.QuotientPullback.BlowupCharts.ExistenceOfBlowupCharts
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
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.QuotientPullback
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup

universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem dominated_generators_eq (i : K →ₐ[k] L) {Y : _root_.Desingularization.LogRegularModels.Model k K} (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (D₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K) {R' : Subalgebra k L}
    (hl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R') {P RY : Subalgebra k K} (hRY : RY ∈ Y) (hP : _root_.Desingularization.LogRegularModels.Dominates (R'.comap i) P)
    (hPY : _root_.Desingularization.LogRegularModels.Dominates P RY) : {f | ∃ R ∈ Y, _root_.Desingularization.LogRegularModels.Dominates P R ∧ f ∈ D₂ R} = D₂ RY := by
  obtain ⟨O, hOval, hOR⟩ :=
    Desingularization.LogResolution.BirationalAlgebra.AffineChartLocalization.exists_isValuationSubalgebra_dominates hl
  have hval : ∀ x : K, x ∈ O.comap i ∨ x⁻¹ ∈ O.comap i := by
    intro x
    rcases hOval (i x) with h | h
    · exact Or.inl h
    · right
      rw [Subalgebra.mem_comap, map_inv₀]
      exact h
  have hOP : _root_.Desingularization.LogRegularModels.Dominates (O.comap i) P :=
    Desingularization.LogResolution.BirationalAlgebra.LocalSubrings.dominates_trans (dominates_comap i hOR) hP
  obtain ⟨-, hsep⟩ := hY
  ext f
  constructor
  · rintro ⟨R, hR, hPR, hf⟩
    have hRRY : R = RY := hsep R hR RY hRY (O.comap i) hval
      (Desingularization.LogResolution.BirationalAlgebra.LocalSubrings.dominates_trans hOP hPR)
      (Desingularization.LogResolution.BirationalAlgebra.LocalSubrings.dominates_trans hOP hPY)
    subst hRRY
    exact hf
  · intro hf
    exact ⟨RY, hRY, hPY, hf⟩

theorem span_pulled_ideal_eq_span_image (F : GradedExtension k K L) {Y : _root_.Desingularization.LogRegularModels.Model k K} (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (D₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K) {R' : Subalgebra k L}
    (hl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R') {RY : Subalgebra k K} (hRY : RY ∈ Y) (ho : LiesOver F.embedding R' RY) :
    _root_.Desingularization.LogRegularModels.spanIn R' (F.pullbackIdeal Y D₂ R') = _root_.Desingularization.LogRegularModels.spanIn R' (F.embedding '' D₂ RY) := by
  have hdom : _root_.Desingularization.LogRegularModels.Dominates (R'.comap F.embedding) RY :=
    (over_iff_dominates_comap F.embedding).mp ho
  have hgen := dominated_generators_eq F.embedding hY D₂ hl hRY
    (Desingularization.LogResolution.BirationalAlgebra.LocalSubrings.dominates_refl _) hdom
  have hle : (R'.comap F.embedding).map F.embedding ≤ R' := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.mp hx
    exact hy
  unfold GradedExtension.pullbackIdeal GradedExtension.degreeZero _root_.Desingularization.LogRegularModels.pullback
  rw [hgen, SncTransfer.span_image_span_eq F.embedding hle]
  simp only [_root_.Desingularization.LogRegularModels.spanIn, Submodule.span_eq]

end

private theorem isPoint_of_mem_normalizedBlowup_of_normal {k K : Type u} [Field k] [Desingularization.PerfectBaseField k]
    [Field K] [Algebra k K] {Y : _root_.Desingularization.LogRegularModels.Model k K}
    {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y)
    (hI : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I) {Q : Subalgebra k K}
    (hQ : Q ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup Y I) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsPoint Q :=
  Desingularization.SemistableReduction.SchemeModels.RegularParameters.isPoint_of_mem
    (NormalizedBlowupChartDescription.isNormalVariety_normalizedBlowup (subalgebraSpectrumProperties k)
      (ChartProperties.normalVarietyProperties k) (ChartProperties.idealSheafAxioms k) (normalizationFinite k)
      (ChartProperties.normalizationInvariant k) (ChartProperties.gradingProperties k) hY hI).1 hQ

theorem snc_over_quotient (k : Type u) [Field k] : SncPullbackAtEnds k := by
  unfold SncPullbackAtEnds
  intro _ K L _ _ _ _ F Y I D₂ hY _ hI hD hsnc _ hBsnc R' hR' hmem
  have hl := (mem_cobordismBlowup_cases F I hY hR').1
  by_cases hzi : F.gradingElement⁻¹ ∈ R'
  · obtain ⟨RY, hRY, hchart, ho⟩ := (mem_product_iff F.embedding F.gradingElement Y R').mp
      (mem_productWithLine_of_inv_mem F I hY hI hR' hzi)
    have hPt := Desingularization.SemistableReduction.SchemeModels.RegularParameters.isPoint_of_mem hY hRY
    obtain ⟨A, hA, hRYA⟩ := id hPt
    have hspan := span_pulled_ideal_eq_span_image F hY D₂ hl hRY ho
    have hsub := ideal_subset_of_isCoherentIdeal D₂ hY hD hRY
    rcases hchart with h | h
    · exact SncTransfer.snc_of_chart_over_point F.embedding hPt (hsnc RY hRY) hsub F.transcendental h ho
        ⟨_, isChart_adjoinElement F hA, mem_spec_adjoinElement_of_mem_spec F.embedding hRYA h⟩ hspan
    · exact SncTransfer.snc_of_chart_over_point F.embedding hPt (hsnc RY hRY) hsub (transcendental_inv F) h ho
        ⟨_, isChart_adjoinElement_inv F hA, mem_spec_adjoinElement_of_mem_spec F.embedding hRYA h⟩ hspan
  · rcases hmem with h | ⟨RY, hRY, ho, g, hg, hg0, hzg, hfg⟩
    · exact absurd h hzi
    obtain ⟨Q, hQ, hQRY, hR'Q, hoQ, hpt⟩ :=
      BlowupCharts.exists_blowup_chart_of_mem F I hY hI hR' hzi hRY ho hg hg0 hzg hfg
    have hQpt := isPoint_of_mem_normalizedBlowup_of_normal hY hI hQ
    have hsubQ : _root_.Desingularization.LogRegularModels.pullback Y D₂ Q ⊆ Q := by
      refine SncTransfer.span_subset_of_subset ?_
      rintro f ⟨R, hR, hQR, hf⟩
      obtain ⟨hRQ, -⟩ := hQR
      exact hRQ (ideal_subset_of_isCoherentIdeal D₂ hY hD hR hf)
    have hdomQ : _root_.Desingularization.LogRegularModels.Dominates (R'.comap F.embedding) Q :=
      (over_iff_dominates_comap F.embedding).mp hoQ
    have hgen := dominated_generators_eq F.embedding hY D₂ hl hRY hdomQ hQRY
    obtain ⟨hQmap, -⟩ := id hoQ
    have hspan : _root_.Desingularization.LogRegularModels.spanIn R' (F.pullbackIdeal Y D₂ R') =
        _root_.Desingularization.LogRegularModels.spanIn R'
          (F.embedding '' _root_.Desingularization.LogRegularModels.pullback Y D₂ Q) := by
      rw [span_pulled_ideal_eq_span_image F hY D₂ hl hRY ho]
      unfold _root_.Desingularization.LogRegularModels.pullback
      rw [hgen, SncTransfer.span_image_span_eq F.embedding hQmap]
    exact SncTransfer.snc_of_chart_over_point F.embedding hQpt (hBsnc Q hQ) hsubQ
      (transcendental_coordinate_div F hg0) hR'Q hoQ hpt hspan

end Desingularization.WeakFactorization.QuotientPullback
