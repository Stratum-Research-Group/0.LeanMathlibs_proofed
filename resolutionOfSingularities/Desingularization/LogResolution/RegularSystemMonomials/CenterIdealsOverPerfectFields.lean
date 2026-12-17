import Desingularization.LogResolution.RegularSystemMonomials.LogChartPredicates
import Desingularization.SemistableReduction.SncBlowups.SncLogCoordinatesNormal
import Desingularization.SemistableReduction.SncBlowups.SncLogCoordinatesOfNormal
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalProperties
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.LogResolution.RegularSystemMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma spanIn_mono_left {S ξ : Subalgebra k K} (h : S ≤ ξ) (X : Set K) : _root_.Desingularization.LogRegularModels.spanIn S X ⊆ _root_.Desingularization.LogRegularModels.spanIn ξ X := by
  intro x hx
  simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span hz
  | zero => exact zero_mem _
  | add z w _ _ hz hw => exact add_mem hz hw
  | smul a z _ hz =>
    have e : (a • z : K) = ((⟨(a : K), h a.2⟩ : ξ) • z) := by
      simp only [Subalgebra.smul_def]
    rw [e]
    exact Submodule.smul_mem _ _ hz

lemma isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : _root_.Desingularization.LogRegularModels.IsUnitIn R a) (hb : _root_.Desingularization.LogRegularModels.IsUnitIn R b) : _root_.Desingularization.LogRegularModels.IsUnitIn R (a * b) := by
  refine ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, ?_⟩
  rw [mul_inv]
  exact mul_mem ha.2.2 hb.2.2

end

theorem centerIdealEqSpanOfExtends_of_perfect (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : Desingularization.LogResolution.RegularSystemMonomials.CenterIdealEqSpanOfExtends k := by
  intro K _ _ π S ξ c y hS hext hξ hmax
  obtain ⟨C, b, hsnc, hb⟩ := hext
  have hSP := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hDF := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.dimensionFormulaAtPoint k
  have hle : ∀ {η : Subalgebra k K}, η ∈ _root_.Desingularization.LogRegularModels.spec S → S ≤ η := by
    rintro η ⟨p, -, rfl⟩ x hx
    exact Algebra.subset_adjoin (Or.inl hx)
  obtain ⟨ξ', hξ', hcl', -, -, -⟩ :=
    Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.exists_face_point_trdeg_eq
      hDF C hS hsnc ∅ (Finset.univ.map b)
  have hset : ((fun i => (C.e i : K)) '' ((∅ : Finset (Fin C.r)) : Set (Fin C.r)) ∪
      C.y '' ((Finset.univ.map b : Finset (Fin C.c)) : Set (Fin C.c))) = Set.range y := by
    ext z
    simp [hb]
  rw [hset] at hcl'
  have hSξ := hle hξ
  have hSξ' := hle hξ'
  ext f
  constructor
  · rintro ⟨hfS, hfn⟩
    have hfn' := hfn hSξ
    rw [hmax] at hfn'
    obtain ⟨β, hβS, hβu, hβf⟩ :=
      (hSP.span_loc (hSP.spec_iff.mp hξ).2).mp hfn'
    rw [← hcl'] at hβf ⊢
    have hβq : β ∉ closureIdeal ξ' S := by
      intro h
      rw [hcl'] at h
      have h2 := spanIn_mono_left hSξ _ h
      rw [← hmax] at h2
      exact h2.2 hβu
    have hβu' : _root_.Desingularization.LogRegularModels.IsUnitIn ξ' β := by
      by_contra hn
      exact hβq ⟨hβS, fun _ => ⟨hSξ' hβS, hn⟩⟩
    refine ⟨hfS, fun _ => ⟨hSξ' hfS, fun hfu => ?_⟩⟩
    exact (hβf.2 hSξ').2 (isUnitIn_mul hβu' hfu)
  · intro hf
    have hf' : f ∈ closureIdeal ξ' S := by rw [hcl']; exact hf
    refine ⟨hf'.1, fun _ => ?_⟩
    rw [hmax]
    exact spanIn_mono_left hSξ _ hf

end Desingularization.LogResolution.RegularSystemMonomials
