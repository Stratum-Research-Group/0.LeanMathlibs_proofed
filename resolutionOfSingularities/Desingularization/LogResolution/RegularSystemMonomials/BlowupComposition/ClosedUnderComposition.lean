import Desingularization.LogResolution.RegularSystemMonomials.PrincipalStages
import Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolutionOfModel
import Desingularization.LogResolution.RegularSystemMonomials.Transversalization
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
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.LogResolution.RegularSystemMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals
universe u

namespace BlowupComposition
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {W : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R' : Subalgebra k K} (h : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W J) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R' ∧ ∃ R ∈ W, _root_.Desingularization.LogRegularModels.Dominates R' R := by
  obtain ⟨R, hR, j, hj, hj0, A, hA, hspec, hdom⟩ := h
  exact ⟨(hB.spec_iff.1 hspec).1, R, hR, hdom⟩

theorem isOpenSubspace_self (hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k) {W : _root_.Desingularization.LogRegularModels.Model k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) : _root_.Desingularization.LogRegularModels.IsOpenSubspace W W := by
  exact ⟨fun _ hR => hR, fun R hR => hV.pt hW hR⟩

theorem le_of_le_of_dominates (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k) {W : _root_.Desingularization.LogRegularModels.Model k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) {R R₁ R' : Subalgebra k K}
    (hR : R ∈ W) (hR₁ : R₁ ∈ W) (hl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R') (hle : R ≤ R') (hd : _root_.Desingularization.LogRegularModels.Dominates R' R₁) : R ≤ R₁ := by
  obtain ⟨R₂, ⟨hR₂, hd₂⟩, -⟩ := hB.centre hl hle
  obtain ⟨hR₂W, hRR₂⟩ := (hV.gen hW hR).1 hR₂
  have heq : R₂ = R₁ := hV.dom_eq hW hR₂W hR₁ hl hd₂ hd
  rw [← heq]
  exact hRR₂

theorem one_mem_of_le_of_one_mem (hI : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties k) {W : _root_.Desingularization.LogRegularModels.Model k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J)
    {R R₁ : Subalgebra k K} (hR : R ∈ W) (hR₁ : R₁ ∈ W) (hle : R ≤ R₁) (h1 : (1 : K) ∈ J R) :
    (1 : K) ∈ J R₁ := by
  rw [hI.gen hW hJ hR hR₁ hle]
  exact Submodule.subset_span h1

theorem one_mem_span_pow {R : Subalgebra k K} {T : Set K} (h : (1 : K) ∈ T) (d : ℕ) :
    (1 : K) ∈ ((Submodule.span R T ^ d : Submodule R K) : Set K) := by
  have h1 : (1 : K) ∈ Submodule.span R T := Submodule.subset_span h
  have h2 := Submodule.pow_mem_pow (Submodule.span R T) h1 d
  rw [one_pow] at h2
  exact h2

theorem one_mem_spanIn_products {R : Subalgebra k K} {T T' : Set K} (h : (1 : K) ∈ T) (h' : (1 : K) ∈ T') :
    (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ a ∈ T, ∃ b ∈ T', f = a * b} := by
  show (1 : K) ∈ (Submodule.span R {f | ∃ a ∈ T, ∃ b ∈ T', f = a * b} : Set K)
  exact Submodule.subset_span ⟨1, h, 1, h', (one_mul 1).symm⟩

end BlowupComposition

open BlowupComposition in
theorem normalizedBlowupCompClosed (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : Desingularization.LogResolution.RegularSystemMonomials.NormalizedBlowupCompClosed k := by
  intro K _ _ X π J J' hX hπ hJ h1 hJ' h1'
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have hV := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k
  have hI := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k
  have hIC := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms k
  have hND := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k
  have hNP := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupProperties k
  have hCE : Desingularization.SemistableReduction.BirationalAlgebra.ClosureExtensionProperties k :=
    Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.closureExtensionProperties k
  have hvar := hND.var hX hJ
  have hVn := hvar.1
  have hpJ := (hI.pull_idl hX (isOpenSubspace_self hV hVn) hvar.2.1.1 hJ).1
  obtain ⟨d₀, hd₀⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupComp.eventually_pull_closeUp_mulIdeal_powIdeal_eq
      hB hND hI hX hJ hJ'
  have hM := (hI.ops ((hI.ops hpJ hpJ).2.2.1 (d₀ + 1)) hJ').1
  refine ⟨_root_.Desingularization.LogRegularModels.extendByClosure
      (_root_.Desingularization.LogRegularModels.normalizedBlowup X J)
      (mulIdeal (powIdeal (_root_.Desingularization.LogRegularModels.pullback X J) (d₀ + 1)) J'),
    Desingularization.SemistableReduction.BirationalAlgebra.ClosureExtensionProperties.isIdealSheaf_closure
      hB hV hVn hM X, ?_,
    Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupComp.normalizedBlowup_closeUp_mulIdeal_eq_iterated
      hB hV hI hIC hND hNP hCE hX hJ hJ' hd₀ (d := d₀ + 1) le_rfl⟩
  intro R hR hπR
  have hJR := h1 R hR hπR
  refine ⟨R.one_mem, fun R' hR' hRR' => ?_⟩
  obtain ⟨hl, R₁, hR₁, hd⟩ := isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup hB hR'
  have hle := le_of_le_of_dominates hB hV hX hR hR₁ hl hRR' hd
  have hJ1 := one_mem_of_le_of_one_mem hI hX hJ hR hR₁ hle hJR
  have hπ1 := one_mem_of_le_of_one_mem hI hX hπ hR hR₁ hle hπR
  have hpull : ∀ {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K}, (1 : K) ∈ I R₁ →
      (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback X I R' := by
    intro I hI1
    show (1 : K) ∈ (Submodule.span R' {f | ∃ R ∈ X, _root_.Desingularization.LogRegularModels.Dominates R' R ∧ f ∈ I R} : Set K)
    exact Submodule.subset_span ⟨R₁, hR₁, hd, hI1⟩
  have hJ'1 := h1' R' hR' (hpull hπ1)
  exact one_mem_spanIn_products (one_mem_span_pow (hpull hJ1) (d₀ + 1)) hJ'1

end Desingularization.LogResolution.RegularSystemMonomials
