import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueLevel
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.NormalizationForms
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelModelConditions
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.LevelIdeals.RestrictedLocalization
universe u

namespace RestrictedLocalization
section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_inclusion_eq_of_le {L L' : FunctionFieldForm g K} (h : L ≤ L') {x : K} (hx : ∃ z : L.FormField, L.incl z = x) : ∃ z : L'.FormField, L'.incl z = x :=
  RingHom.mem_fieldRange.1 ((show (L.E, L.incl.fieldRange) ≤ (L'.E, L'.incl.fieldRange) from h).2 (RingHom.mem_fieldRange.2 hx))

theorem exists_le_forall_mem_range_inclusion (hD : FieldFormsDirected.{u}) (L : FunctionFieldForm g K) (s : Finset K) :
    ∃ L' : FunctionFieldForm g K, L ≤ L' ∧ ∀ x ∈ s, ∃ z : L'.FormField, L'.incl z = x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨L, le_rfl, by simp⟩
  | insert a s _ ih =>
    obtain ⟨L', hL', h'⟩ := ih
    obtain ⟨L'', hL'', ha⟩ := (hD kk g K).2.1 L' a
    refine ⟨L'', hL'.trans hL'', fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ha
    · exact exists_inclusion_eq_of_le hL'' (h' x hx)

theorem inclusion_mem_span_image (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) {T : Set L.FormField} {x : L.FormField}
    (hx : x ∈ Submodule.span (L.restrictSubalgebra R) T) : L.incl x ∈ Submodule.span R (L.incl '' T) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    have := Submodule.smul_mem _ (⟨L.incl r, r.2⟩ : R) hx
    rwa [Subalgebra.smul_def, smul_eq_mul] at this

theorem inclusion_mem_sq_span_nonunitsIn (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) {x : L.FormField}
    (hx : x ∈ (Submodule.span (L.restrictSubalgebra R) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra R)) * Submodule.span (L.restrictSubalgebra R) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra R)) :
      Submodule (L.restrictSubalgebra R) L.FormField)) :
    L.incl x ∈ (Submodule.span R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) * Submodule.span R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) : Submodule R K) := by
  have hsub : L.incl '' Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra R) ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
    rintro _ ⟨z, hz, rfl⟩; exact (mem_nonunitsIn_restrictSubalgebra_iff L R z).1 hz
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem a ha b hb =>
    rw [map_mul]
    exact Submodule.mul_mem_mul (Submodule.span_mono hsub (inclusion_mem_span_image L R ha)) (Submodule.span_mono hsub (inclusion_mem_span_image L R hb))
  | add x _ y _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
end
end RestrictedLocalization

end Desingularization.SemistableReduction.LevelIdeals
