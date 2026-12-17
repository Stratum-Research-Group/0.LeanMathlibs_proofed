import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.NormalizationIdealConditions
import Desingularization.NormalizedBlowupModels.ToricLogRegularity
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModel
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphism
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebra
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
import Desingularization.SemistableReduction.Patching.NormalizedBlowupIntegrallyClosed
import Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.IdealSheafOfCoherentIdeal
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.RegularSncBlowups
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SchemeModels
universe u

namespace NormalizationMaps
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] [QuasiSeparatedSpace S]
  (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K) (hNF : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite k)

theorem sectionsSubalgebra_le_normalize {U : S.Opens} (hU : IsAffineOpen U) (hη : genericPoint S ∈ U) {z : K}
    (hz : z ∈ Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsSubalgebra (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M hNF) (Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization S ⁻¹ᵁ U) (Desingularization.SemistableReduction.SchemeModels.Normalization.genericPoint_normalization_mem_preimage hη)) :
    z ∈ _root_.Desingularization.LogRegularModels.normalization (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsSubalgebra M U hη) := by
  obtain ⟨b, rfl⟩ := hz
  obtain ⟨p, hpm, hp⟩ :=
    Desingularization.SemistableReduction.SchemeModels.Normalization.isIntegral_sectionsToField_normalizationModel
      M hNF hη hU b
  apply Algebra.subset_adjoin
  show _root_.IsIntegral (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsSubalgebra M U hη) _
  let φ : Γ(S, U) →+* Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsSubalgebra M U hη :=
    (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsToField M U hη).rangeRestrict
  refine ⟨p.map φ, hpm.map φ, ?_⟩
  rw [Polynomial.eval₂_map]
  convert hp using 2
  · ext a
    rfl
  · rfl

end NormalizationMaps

theorem pushforwardIdealEqSpan_of_idealEqSpan (k : Type u) [Field k] (hIA : Desingularization.SemistableReduction.RegularSncBlowups.IdealOfIdealSheafEqSpanSections k) : Desingularization.SemistableReduction.RegularSncBlowups.PushforwardIdealEqSpan k := by
  intro K _ _ S _ _ M hNF Jb hV hJb U hU hη E hEA hEmul hJE x hx
  haveI := Normalization.isFinite_fromNormalization M hNF
  have hU' : IsAffineOpen (Normalization.fromNormalization S ⁻¹ᵁ U) := hU.preimage _
  have hη' := Normalization.genericPoint_normalization_mem_preimage hη
  set M' := Normalization.normalizationModel M hNF with hM'
  set J := SectionSubalgebras.idealSheafOfCoherentIdeal M' hV hJb with hJ
  set A' := SectionSubalgebras.sectionsSubalgebra M' (Normalization.fromNormalization S ⁻¹ᵁ U) hη' with hA'
  set T' : Set K := SectionSubalgebras.sectionsToField M' (Normalization.fromNormalization S ⁻¹ᵁ U) hη' '' (J.ideal ⟨_, hU'⟩) with hT'
  have hN : ∀ x' ∈ Normalization.fromNormalization S ⁻¹ᵁ U,
      LogRegularModels.spanIn (M'.stalkSubalgebra x') T' = LogRegularModels.spanIn (M'.stalkSubalgebra x') E := by
    intro x' hx'
    rw [← hIA _ M' J ⟨_, hU'⟩ hη' x' hx', hJ, SectionSubalgebras.idealOfIdealSheaf_idealSheafOfCoherentIdeal]
    exact hJE x' hx'
  have hT'span : ∀ r ∈ Submodule.span A' T', r ∈ T' := by
    intro r hr
    induction hr using Submodule.span_induction with
    | mem y hy => exact hy
    | zero => exact ⟨0, zero_mem _, map_zero _⟩
    | add y z _ _ hy hz =>
      obtain ⟨a, ha, rfl⟩ := hy
      obtain ⟨b, hb, rfl⟩ := hz
      exact ⟨a + b, add_mem ha hb, map_add _ _ _⟩
    | smul c y _ hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      obtain ⟨c', hc'⟩ := c.2
      refine ⟨c' * a, Ideal.mul_mem_left _ _ ha, ?_⟩
      rw [map_mul, Subalgebra.smul_def]
      exact congrArg (· * _) hc'
  rw [hIA _ M ((SectionSubalgebras.idealSheafOfCoherentIdeal M' hV hJb).map (Normalization.fromNormalization S)) ⟨U, hU⟩ hη x hx,
    Scheme.IdealSheafData.ideal_map_of_isAffineHom]
  unfold LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro t ⟨a, ha, rfl⟩
    have ht' : SectionSubalgebras.sectionsToField M U hη a ∈ T' :=
      ⟨_, ha, Normalization.sectionsToField_normalizationModel_app M hNF hη a⟩
    have hall : ∀ x' ∈ Normalization.fromNormalization S ⁻¹ᵁ U,
        SectionSubalgebras.sectionsToField M U hη a ∈ LogRegularModels.spanIn (M'.stalkSubalgebra x') E := fun x' hx' =>
      hN x' hx' ▸ Submodule.subset_span ht'
    have hspan := SectionSubalgebras.mem_span_sectionsSubalgebra_of_forall_mem_span M' hU' hη' hall
    suffices key : ∀ r ∈ Submodule.span A' E,
        ∀ h ∈ _root_.Desingularization.LogRegularModels.normalization (SectionSubalgebras.sectionsSubalgebra M U hη),
          h * r ∈ Submodule.span (M.stalkSubalgebra x) E by
      simpa using key _ hspan 1 (one_mem _)
    intro r hr
    induction hr using Submodule.span_induction with
    | mem y hy => exact fun h hh => Submodule.subset_span (hEmul h hh y hy)
    | zero => exact fun h _ => by simp
    | add y z _ _ hy hz =>
      intro h hh
      rw [mul_add]
      exact add_mem (hy h hh) (hz h hh)
    | smul c y _ hy =>
      intro h hh
      have hc := NormalizationMaps.sectionsSubalgebra_le_normalize M hNF hU hη c.2
      have e : h * (c • y) = (h * (c : K)) * y := by rw [mul_assoc]; rfl
      rw [e]
      exact hy _ (mul_mem hh hc)
  · rw [Submodule.span_le]
    intro e he
    apply Submodule.subset_span
    obtain ⟨a, rfl⟩ := hEA he
    have hmem : SectionSubalgebras.sectionsToField M' (Normalization.fromNormalization S ⁻¹ᵁ U) hη'
        ((Normalization.fromNormalization S).app U a) ∈ T' := by
      apply hT'span
      apply SectionSubalgebras.mem_span_sectionsSubalgebra_of_forall_mem_span M' hU' hη'
      intro x' hx'
      rw [hN x' hx']
      refine Submodule.subset_span ?_
      rw [show SectionSubalgebras.sectionsToField M' (Normalization.fromNormalization S ⁻¹ᵁ U) hη' ((Normalization.fromNormalization S).app U a)
        = SectionSubalgebras.sectionsToField M U hη a from Normalization.sectionsToField_normalizationModel_app M hNF hη a]
      exact he
    obtain ⟨b, hb, hbe⟩ := hmem
    refine ⟨a, ?_, rfl⟩
    have hba := SectionSubalgebras.sectionsToField_injective M' _ hη' hbe
    show (Normalization.fromNormalization S).app U a ∈ J.ideal ⟨_, hU'⟩
    rw [← hba]
    exact hb

end Desingularization.SemistableReduction.RegularSncBlowups
