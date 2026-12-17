import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormsOverSubfield
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_inclusion_eq_of_le {L L' : FunctionFieldFormOver g B K} (h : L ≤ L') (y : L.FormField) : ∃ y' : L'.FormField, L'.incl y' = L.incl y := by
  have h2 : L.incl.fieldRange ≤ L'.incl.fieldRange := h.2
  exact RingHom.mem_fieldRange.1 (h2 (RingHom.mem_fieldRange.2 ⟨y, rfl⟩))

theorem baseChangeSubalgebra_le_baseChangeSubalgebra_restrict_of_le {L L' : FunctionFieldFormOver g B K} (h : L ≤ L') (S : Subalgebra L.valuation.integer L.FormField) (R : Subalgebra g.vE.integer K)
    (hSR : ∀ y ∈ S, L.incl y ∈ R) : L.baseChangeSubalgebra S ≤ L'.baseChangeSubalgebra (L'.restrictSubalgebra R) := Algebra.adjoin_le (by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨y', hy'⟩ := exists_inclusion_eq_of_le h y
  exact Algebra.subset_adjoin ⟨y', show L'.incl y' ∈ R by rw [hy']; exact hSR y hy, hy'⟩)

theorem baseChangeSubalgebra_restrictSubalgebra_le (L : FunctionFieldFormOver g B K) (R : Subalgebra g.vE.integer K) : L.baseChangeSubalgebra (L.restrictSubalgebra R) ≤ R :=
  Algebra.adjoin_le (by rintro _ ⟨y, hy, rfl⟩; exact hy)

end

theorem hasFormMonotoneOverSubfield : HasFormMonotoneOverSubfield.{u} := by
  intro kk _ g B K _ _ L L' h
  refine ⟨fun A hA => ?_, fun R I hI => ?_⟩
  · have hSR : ∀ y ∈ L.restrictSubalgebra A, L.incl y ∈ A := fun y hy => hy
    exact le_antisymm (fun x hx => baseChangeSubalgebra_le_baseChangeSubalgebra_restrict_of_le h (L.restrictSubalgebra A) A hSR (by rw [← hA]; exact hx)) (baseChangeSubalgebra_restrictSubalgebra_le L' A)
  · unfold IsIdealDefinedOverForm at hI ⊢
    refine Set.Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)
    · rw [hI] at hx
      have hsub : L.incl '' L.restrictSet I ⊆ L'.incl '' L'.restrictSet I := by
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨y', hy'⟩ := exists_inclusion_eq_of_le h y
        exact ⟨y', show L'.incl y' ∈ I by rw [hy']; exact hy, hy'⟩
      exact Submodule.span_mono hsub hx
    · have hsub : L'.incl '' L'.restrictSet I ⊆ (Submodule.span R (L.incl '' L.restrictSet I) : Set K) := by
        rintro _ ⟨y, hy, rfl⟩
        have hy2 : L'.incl y ∈ I := hy
        rw [hI] at hy2
        exact hy2
      have hx' : x ∈ L.extendIdeal R (L.restrictSet I) := Submodule.span_le.2 hsub hx
      rw [← hI] at hx'
      exact hx'

end Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield
