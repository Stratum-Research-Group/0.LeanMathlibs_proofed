import Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup.ExceptionalIdeal
import Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine.RegularityOfProduct
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine

universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem normalize_le_of_le_of_isNormal {E : Type u} [Field E] [Algebra k E] {A R : Subalgebra k E} (hAR : A ≤ R) (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal R) : Desingularization.LogRegularModels.normalization A ≤ R := by
  refine Algebra.adjoin_le ?_
  intro x hx
  apply hR
  obtain ⟨p, hmonic, heval⟩ := (hx : IsIntegral (↥A) x)
  refine ⟨p.map (Subalgebra.inclusion hAR).toRingHom, hmonic.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact heval

theorem isUnitIn_of_dominates {R D : Subalgebra k L} (hd : _root_.Desingularization.LogRegularModels.Dominates R D) {x : L} (hx : x ∈ D) (hu : _root_.Desingularization.LogRegularModels.IsUnitIn R x) : _root_.Desingularization.LogRegularModels.IsUnitIn D x := by
  by_contra h
  exact (hd.2 ⟨hx, h⟩).2 hu

theorem mem_normalizedBlowup_chart_spec {W : _root_.Desingularization.LogRegularModels.Model k L} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k L} {R' : Subalgebra k L} (h : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W J) :
    ∃ R₀ ∈ W, ∃ j ∈ J R₀, j ≠ 0 ∧
      R' ∈ _root_.Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((R₀ : Set L) ∪ (fun f => f / j) '' J R₀))) ∧
      _root_.Desingularization.LogRegularModels.Dominates R' R₀ := by
  obtain ⟨R₀, hR₀, j, hj, hj0, A, rfl, hR', hdom⟩ := h
  exact ⟨R₀, hR₀, j, hj, hj0, hR', hdom⟩

theorem transcendental_coordinate_div (F : GradedExtension k K L) {g : K} (hg : g ≠ 0) : Transcendental F.embedding.fieldRange (F.gradingElement / F.embedding g) := by
  have hc : F.embedding g ≠ 0 := (map_ne_zero F.embedding).2 hg
  intro h
  apply F.transcendental
  have ht : F.gradingElement = F.gradingElement / F.embedding g * F.embedding g := by
    field_simp
  rw [ht]
  exact h.mul (isAlgebraic_algebraMap (⟨F.embedding g, AlgHom.mem_fieldRange.2 ⟨g, rfl⟩⟩ : F.embedding.fieldRange))

theorem adjoin_range_coordinate_div_eq_top (F : GradedExtension k K L) {g : K} (hg : g ≠ 0) :
    IntermediateField.adjoin k (Set.range F.embedding ∪ Set.range (fun _ : Fin 1 => F.gradingElement / F.embedding g)) = ⊤ := by
  have hc : F.embedding g ≠ 0 := (map_ne_zero F.embedding).2 hg
  rw [eq_top_iff, ← F.adjoin_eq_top, IntermediateField.adjoin_le_iff]
  rintro x (⟨y, rfl⟩ | hx)
  · exact IntermediateField.subset_adjoin k _ (Or.inl ⟨y, rfl⟩)
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    have hm := mul_mem (IntermediateField.subset_adjoin k _ (Or.inr ⟨0, rfl⟩) :
        F.gradingElement / F.embedding g ∈ IntermediateField.adjoin k
          (Set.range F.embedding ∪ Set.range (fun _ : Fin 1 => F.gradingElement / F.embedding g)))
      (IntermediateField.subset_adjoin k _ (Or.inl ⟨g, rfl⟩))
    rwa [div_mul_cancel₀ _ hc] at hm

end
end Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup
