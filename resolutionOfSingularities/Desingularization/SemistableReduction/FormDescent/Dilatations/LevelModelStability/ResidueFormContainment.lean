import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LevelFormData
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.LevelFormData
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
open scoped BigOperators NNReal

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

universe u

theorem residueFormEventuallyContains_of_fieldFormsDirected {kk : Type u} [Field kk] (g : RankOneBase kk) (hd : FieldFormsDirected.{u}) : ResidueFormEventuallyContains g := by
  intro A ξ c D L₁ hne
  have dir := (hd kk g A.K).1
  obtain ⟨sE, hsE⟩ := L₁.fin
  obtain ⟨sK, hsK⟩ := L₁.fg
  have h1 : EventuallyLarge fun L : FunctionFieldForm g A.K => ∀ e ∈ (sE : Set g.Eb), e ∈ L.E :=
    EventuallyLarge.forall_of_finite hne dir sE.finite_toSet fun e _ => by
      obtain ⟨L0⟩ := hne
      obtain ⟨L', -, he⟩ := (hd kk g A.K).2.2 L0 e
      exact ⟨L', fun L hL => hL.1 he⟩
  have h2 : EventuallyLarge fun L : FunctionFieldForm g A.K =>
      ∀ x ∈ (sK : Set L₁.FormField), ∃ w : ξ, D.ρ w = L₁.incl x ∧ ∃ y : L.FormField, L.incl y = w :=
    EventuallyLarge.forall_of_finite hne dir sK.finite_toSet fun x _ => by
      obtain ⟨w, hw⟩ := D.res.res.1 (L₁.incl x)
      obtain ⟨L0⟩ := hne
      obtain ⟨L', -, y, hy⟩ := (hd kk g A.K).2.1 L0 (w : A.K)
      refine ⟨L', fun L hL => ⟨w, hw, ?_⟩⟩
      have hmem : (w : A.K) ∈ L'.incl.fieldRange := ⟨y, hy⟩
      exact hL.2 hmem
  obtain ⟨L₀, hL₀⟩ := EventuallyLarge.and dir h1 h2
  refine ⟨L₀, fun L hL Rd Fm => ?_⟩
  obtain ⟨k1, k2⟩ := hL₀ L hL
  have hE : L₁.E ≤ L.E := by
    rw [hsE]
    exact Subfield.closure_le.2 (Set.union_subset L.le k1)
  refine ⟨hE, ?_⟩
  rintro _ ⟨z, rfl⟩
  have hz : z ∈ (IntermediateField.adjoin L₁.E (sK : Set L₁.FormField)).toSubfield := by
    rw [hsK]
    trivial
  rw [IntermediateField.adjoin_toSubfield] at hz
  have hle : Subfield.closure (Set.range (algebraMap L₁.E L₁.FormField) ∪ (sK : Set L₁.FormField)) ≤
      (Fm.ι.fieldRange).comap L₁.incl := by
    refine Subfield.closure_le.2 ?_
    rintro x (⟨e, rfl⟩ | hx)
    · show L₁.incl (algebraMap _ _ e) ∈ Fm.ι.fieldRange
      rw [L₁.compat]
      exact ⟨algebraMap L.E Rd.KT ⟨e, hE e.2⟩, Fm.compat _⟩
    · obtain ⟨w, hw, y, hy⟩ := k2 x hx
      refine ⟨Rd.ρs ⟨y, by show L.incl y ∈ ξ; rw [hy]; exact w.2⟩, ?_⟩
      rw [Fm.tie, ← hw]
      congr 1
      exact Subtype.ext hy
  exact hle hz

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
