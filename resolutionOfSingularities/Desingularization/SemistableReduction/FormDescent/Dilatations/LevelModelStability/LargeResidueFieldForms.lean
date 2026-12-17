import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.FormSpace
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.NonemptyResidueFieldForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormsOverSubfield
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Mathlib
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.SemistableRefinement
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
universe u

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem eventuallyLarge_le_toFunctionFieldForm (hd : FieldFormsDirected.{u}) {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {ξ : Subalgebra g.vE.integer A.K} {c : ℕ} (D : NormalizedResidueFrame A ξ c)
    (hn : Nonempty (FunctionFieldForm g A.K)) (LT₀ : FunctionFieldForm g D.K') :
    EventuallyLarge fun L : FunctionFieldForm g A.K => ∀ (Rd : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LevelResidueField A ξ L) (Fm : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.ResidueFieldForm D L Rd), LT₀ ≤ Fm.toFunctionFieldForm := by
  have dir := (hd kk g A.K).1
  obtain ⟨s, hs⟩ := LT₀.fin
  obtain ⟨t, ht⟩ := LT₀.fg
  choose X hX using fun y : LT₀.FormField => D.res.res.1 (LT₀.incl y)
  obtain ⟨L₀, hL₀⟩ := EventuallyLarge.and dir
    (EventuallyLarge.forall_of_finite hn dir s.finite_toSet (P := fun c L => c ∈ L.E) fun c _ => eventually_mem_subfield hd hn c)
    (EventuallyLarge.forall_of_finite hn dir t.finite_toSet (P := fun y L => ((X y : ξ) : A.K) ∈ L.incl.fieldRange) fun y _ => eventually_mem_fieldRange hd hn _)
  refine ⟨L₀, fun L hL Rd Fm => ?_⟩
  obtain ⟨h1, h2⟩ := hL₀ L hL
  have hE : LT₀.E ≤ L.E := by
    rw [hs]
    exact Subfield.closure_le.2 (Set.union_subset L.le h1)
  refine ⟨hE, ?_⟩
  rintro _ ⟨y, rfl⟩
  show LT₀.incl y ∈ Fm.ι.fieldRange
  have hy : y ∈ IntermediateField.adjoin LT₀.E (t : Set LT₀.FormField) := ht ▸ IntermediateField.mem_top
  induction hy using IntermediateField.adjoin_induction with
  | mem y hy =>
    obtain ⟨w, hw⟩ := RingHom.mem_fieldRange.1 (h2 y hy)
    have hwξ : w ∈ L.restrictSubalgebra ξ := by
      show L.incl w ∈ ξ
      rw [hw]; exact (X y).2
    refine RingHom.mem_fieldRange.2 ⟨Rd.ρs ⟨w, hwξ⟩, ?_⟩
    rw [Fm.tie, ← hX y]
    exact congrArg D.ρ (Subtype.ext hw)
  | algebraMap e =>
    refine RingHom.mem_fieldRange.2 ⟨algebraMap L.E Rd.KT ⟨(e : g.Eb), hE e.2⟩, ?_⟩
    rw [Fm.compat, LT₀.compat]
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | inv a _ ha => rw [map_inv₀]; exact inv_mem ha
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb

theorem eventuallyLarge_forall_residueFieldForm (hd : FieldFormsDirected.{u}) {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {ξ : Subalgebra g.vE.integer A.K} {c : ℕ} (D : NormalizedResidueFrame A ξ c)
    (hn : Nonempty (FunctionFieldForm g A.K)) {P : FunctionFieldForm g D.K' → Prop} (h : EventuallyLarge P) :
    EventuallyLarge fun L : FunctionFieldForm g A.K => ∀ (Rd : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LevelResidueField A ξ L) (Fm : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.ResidueFieldForm D L Rd), P Fm.toFunctionFieldForm := by
  obtain ⟨LT₀, h₀⟩ := h
  exact eventuallyLarge_mono (eventuallyLarge_le_toFunctionFieldForm hd D hn LT₀) fun L hL Rd Fm => h₀ _ (hL Rd Fm)

end
end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
