import Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine.GradedAndCobordismIdeals
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism

universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem ideal_axioms : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties k := by
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have hG := Desingularization.SemistableReduction.BirationalAlgebra.gradingProperties_of_subalgebraSpectrumProperties k hB
  have hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k :=
    { pt := fun hW hR => NormalVarietyProperties.exists_chart_of_mem_variety hW hR
      dom_eq := fun hW hR hR' hS h1 h2 => NormalVarietyProperties.eq_of_dominates_of_mem_variety hB hW hR hR' hS h1 h2
      gen := fun hW hR => NormalVarietyProperties.mem_spec_iff_mem_variety_and_le hB hW hR
      chart_mem := fun hW hA hR hle => NormalVarietyProperties.mem_spec_of_le_of_mem_variety hB hW hA hR hle
      top := fun hW => NormalVarietyProperties.top_mem_of_isNormalVariety hB hW
      spec_var := fun hA => NormalVarietyProperties.isNormalVariety_spec_of_isAffineChart hB hA
      basis := fun hV hR hA hRA => NormalVarietyProperties.exists_spec_away_subset_of_isOpenIn hB hV hR hA hRA
      basis_inv := fun hV hR hA hGA hRA => NormalVarietyProperties.exists_homogeneous_spec_away_subset hB hG hV hR hA hGA hRA
      inter := fun h1 h2 => NormalVarietyProperties.isOpenIn_inter_of_isOpenIn hB h1 h2
      subcover := fun U hW hU => NormalVarietyProperties.exists_finite_subcover_of_isOpenIn hB U hW hU
      openVar := NormalVarietyProperties.isVarietyOfIsOpen hB
      inv_cover := fun hW hG' => NormalVarietyProperties.exists_finite_invariant_chart_cover_of_invSpace hB hW hG'
      above := fun hW hA => NormalVarietyProperties.isOpenIn_setOf_le_of_fg hB hG hW hA
      preim := fun hW' _ _ hV => NormalVarietyProperties.isOpenIn_setOf_dominates_of_isOpenIn hB hG hW' hV
      noeth := fun hW => NormalVarietyProperties.wellFounded_ssuperset_isOpenIn hB hW
      eq_of_over := fun hW hW' h1 h2 => NormalVarietyProperties.eq_of_forall_exists_dominates hB hW hW' h1 h2 }
  exact Desingularization.SemistableReduction.BirationalAlgebra.coherentIdealProperties_of_normalVarietyProperties hB hG hV

theorem exists_chart_at_point (F : GradedExtension k K L) {Y : _root_.Desingularization.LogRegularModels.Model k K} (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hI : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I)
    {R' : Subalgebra k L} (h : R' ∈ productWithProjectiveLine F.embedding F.gradingElement Y) :
    ∃ (A : Subalgebra k K) (S : Set K), Desingularization.LogRegularModels.IsAffineChart A ∧ _root_.Desingularization.LogRegularModels.spec A ⊆ Y ∧ S ⊆ A ∧ (∃ f ∈ S, f ≠ 0) ∧
      (∀ R ∈ _root_.Desingularization.LogRegularModels.spec A, I R = _root_.Desingularization.LogRegularModels.spanIn R S) ∧ (R' ∈ _root_.Desingularization.LogRegularModels.spec (adjoinElement F.embedding A F.gradingElement) ∨ R' ∈ _root_.Desingularization.LogRegularModels.spec (adjoinElement F.embedding A F.gradingElement⁻¹)) := by
  obtain ⟨R, hRY, hR'R, -⟩ := (mem_product_iff F.embedding F.gradingElement Y R').1 h
  obtain ⟨A, hA, hRA, hAY⟩ := NormalVarietyProperties.exists_chart_of_mem_variety hY hRY
  obtain ⟨S, -, hSA, hf, hIS⟩ := hI A hA hAY
  refine ⟨A, S, hA, hAY, hSA, hf, hIS, ?_⟩
  rcases hR'R with h1 | h1
  · exact Or.inl (mem_spec_adjoinElement_of_mem_spec F.embedding hRA h1)
  · exact Or.inr (mem_spec_adjoinElement_of_mem_spec F.embedding hRA h1)

variable (F : GradedExtension k K L) {Y : _root_.Desingularization.LogRegularModels.Model k K} (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hI : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I)
include hY hI

theorem pullbackIdeal_isIdeal : _root_.Desingularization.LogRegularModels.IsCoherentIdeal (productWithProjectiveLine F.embedding F.gradingElement Y) (pullbackIdeal F.embedding Y I) := by
  refine (ideal_axioms (k := k)).loc ?_
  intro R' hR'
  obtain ⟨A, S, hA, hAY, hSA, ⟨f, hfS, hf0⟩, hIS, hR'A⟩ := exists_chart_at_point F hY hI hR'
  have hmem : F.embedding f ∈ F.embedding '' S := Set.mem_image_of_mem _ hfS
  have hne : F.embedding f ≠ 0 := (map_ne_zero F.embedding).mpr hf0
  rcases hR'A with h1 | h1
  · exact ⟨adjoinElement F.embedding A F.gradingElement, F.embedding '' S, isChart_adjoinElement F hA, h1,
      generatedOn_pullbackIdeal hY hAY hSA hIS _, F.embedding f, hmem, hne⟩
  · exact ⟨adjoinElement F.embedding A F.gradingElement⁻¹, F.embedding '' S, isChart_adjoinElement_inv F hA, h1,
      generatedOn_pullbackIdeal hY hAY hSA hIS _, F.embedding f, hmem, hne⟩

theorem pullbackIdeal_invariant : F.grading.IsInvariantIdeal (productWithProjectiveLine F.embedding F.gradingElement Y) (pullbackIdeal F.embedding Y I) := by
  refine (ideal_axioms (k := k)).inv_loc ?_
  intro R' hR'
  obtain ⟨A, S, hA, hAY, hSA, -, hIS, hR'A⟩ := exists_chart_at_point F hY hI hR'
  have hhom : ∀ f ∈ F.embedding '' S, IsHomogeneous F.grading f := by
    rintro _ ⟨a, -, rfl⟩
    exact isHomogeneous_map F a
  rcases hR'A with h1 | h1
  · exact ⟨adjoinElement F.embedding A F.gradingElement, F.embedding '' S, isChart_adjoinElement F hA,
      adjoinElement_invariant F A (isHomogeneous_parameter F), h1, generatedOn_pullbackIdeal hY hAY hSA hIS _, hhom⟩
  · exact ⟨adjoinElement F.embedding A F.gradingElement⁻¹, F.embedding '' S, isChart_adjoinElement_inv F hA,
      adjoinElement_invariant F A (isHomogeneous_parameter_inv F), h1, generatedOn_pullbackIdeal hY hAY hSA hIS _, hhom⟩

theorem gradedIdeal_isIdeal : _root_.Desingularization.LogRegularModels.IsCoherentIdeal (productWithProjectiveLine F.embedding F.gradingElement Y) (gradedIdeal F.embedding F.gradingElement Y (cobordismIdeals I) (fun _ => Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal)) := by
  refine (ideal_axioms (k := k)).loc ?_
  intro R' hR'
  obtain ⟨A, S, hA, hAY, hSA, -, hIS, hR'A⟩ := exists_chart_at_point F hY hI hR'
  rcases hR'A with h1 | h1
  · exact ⟨adjoinElement F.embedding A F.gradingElement, F.embedding '' S ∪ {F.gradingElement}, isChart_adjoinElement F hA, h1,
      generatedOn_gradedIdeal hY hAY hSA hIS _, F.gradingElement, Set.mem_union_right _ rfl, parameter_ne_zero F⟩
  · exact ⟨adjoinElement F.embedding A F.gradingElement⁻¹, {1}, isChart_adjoinElement_inv F hA, h1,
      generatedOn_gradedIdeal_inv hY hAY hSA hIS (parameter_ne_zero F), 1, Set.mem_singleton 1, one_ne_zero⟩

theorem gradedIdeal_invariant : F.grading.IsInvariantIdeal (productWithProjectiveLine F.embedding F.gradingElement Y) (gradedIdeal F.embedding F.gradingElement Y (cobordismIdeals I) (fun _ => Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal)) := by
  refine (ideal_axioms (k := k)).inv_loc ?_
  intro R' hR'
  obtain ⟨A, S, hA, hAY, hSA, -, hIS, hR'A⟩ := exists_chart_at_point F hY hI hR'
  rcases hR'A with h1 | h1
  · refine ⟨adjoinElement F.embedding A F.gradingElement, F.embedding '' S ∪ {F.gradingElement}, isChart_adjoinElement F hA,
      adjoinElement_invariant F A (isHomogeneous_parameter F), h1, generatedOn_gradedIdeal hY hAY hSA hIS _, ?_⟩
    rintro f (⟨a, -, rfl⟩ | hf)
    · exact isHomogeneous_map F a
    · rw [Set.mem_singleton_iff.1 hf]
      exact isHomogeneous_parameter F
  · refine ⟨adjoinElement F.embedding A F.gradingElement⁻¹, {1}, isChart_adjoinElement_inv F hA,
      adjoinElement_invariant F A (isHomogeneous_parameter_inv F), h1, generatedOn_gradedIdeal_inv hY hAY hSA hIS (parameter_ne_zero F), ?_⟩
    intro f hf
    rw [Set.mem_singleton_iff.1 hf]
    exact isHomogeneous_one F

theorem cosupport_gradedIdeal : _root_.Desingularization.LogRegularModels.IsCosupportedIn (productWithProjectiveLine F.embedding F.gradingElement Y) (gradedIdeal F.embedding F.gradingElement Y (cobordismIdeals I) (fun _ => Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal))
    (_root_.Desingularization.LogRegularModels.pullback (productWithProjectiveLine F.embedding F.gradingElement Y) (pullbackIdeal F.embedding Y I)) := by
  intro R' hR'
  rw [(ideal_axioms (k := k)).pull_self (isVariety_product F hY) (pullbackIdeal_isIdeal F hY hI) hR']
  obtain ⟨A, S, hA, hAY, hSA, -, hIS, hR'A⟩ := exists_chart_at_point F hY hI hR'
  have hsub : ∀ {v : L}, R' ∈ _root_.Desingularization.LogRegularModels.spec (adjoinElement F.embedding A v) →
      F.embedding '' S ⊆ (R' : Set L) := by
    intro v hv
    rintro _ ⟨a, ha, rfl⟩
    exact NormalVarietyProperties.le_of_mem_spec hv (map_le_adjoinElement F.embedding A v (Subalgebra.mem_map.2 ⟨a, hSA ha, rfl⟩))
  have key : pullbackIdeal F.embedding Y I R' ⊆ gradedIdeal F.embedding F.gradingElement Y (cobordismIdeals I)
      (fun _ => Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal) R' ∧
      pullbackIdeal F.embedding Y I R' ⊆ (R' : Set L) := by
    rcases hR'A with h1 | h1
    · obtain ⟨-, hP⟩ := generatedOn_pullbackIdeal (i := F.embedding) hY hAY hSA hIS F.gradingElement
      obtain ⟨-, hG⟩ := generatedOn_gradedIdeal (i := F.embedding) hY hAY hSA hIS F.gradingElement
      rw [hP R' h1, hG R' h1]
      exact ⟨spanIn_mono Set.subset_union_left, spanIn_subset_of_subset (hsub h1)⟩
    · obtain ⟨-, hP⟩ := generatedOn_pullbackIdeal (i := F.embedding) hY hAY hSA hIS F.gradingElement⁻¹
      obtain ⟨-, hG⟩ := generatedOn_gradedIdeal_inv (i := F.embedding) hY hAY hSA hIS (parameter_ne_zero F)
      rw [hP R' h1, hG R' h1]
      refine ⟨spanIn_subset_spanIn ?_, spanIn_subset_of_subset (hsub h1)⟩
      rw [spanIn_one_eq]
      exact hsub h1
  intro f hf
  change f ∈ (R' : Set L) ∧ ∃ n : ℕ, f ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn R' _
  exact ⟨key.2 hf, 1, by rw [pow_one]; exact subset_spanIn (key.1 hf)⟩

end
end Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine
