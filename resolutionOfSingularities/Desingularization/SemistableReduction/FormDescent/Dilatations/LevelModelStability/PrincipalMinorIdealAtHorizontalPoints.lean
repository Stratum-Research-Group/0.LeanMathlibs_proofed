import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ConormalMinors
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.RestrictSubalgebraLiesOver
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.LevelFormData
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

open Desingularization.SemistableReduction.LevelSubrings
open Desingularization.SemistableReduction.LevelIdeals.FormSpace
open Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.RestrictionLiesOver

universe u

theorem principalMinorIdealAtHorizontalPoints_of_varietyProperties {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] (lV : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation) : PrincipalMinorIdealAtHorizontalPoints g := by
  intro A ξ c D a₁ hin L Rd Fm dat ys hys hcut R hR hv
  have hV := lV L.toDiscreteSubfieldOver
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd₀⟩ := id hR
  have hvarY : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (L.formSpace A.variety) := by
    rw [← model_eq_formSpace dat.sp]
    exact dat.sp.var
  have hvarT : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace (L.formSpace A.variety) Rd.ρs) := by
    rw [dat.res, ← model_eq_formSpace dat.sT]
    exact dat.sT.var
  have hloc : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra (Fm.toFunctionFieldForm.restrictSubalgebra R) := by
    obtain ⟨A1, -, h1, -⟩ := hV.pt dat.s1.var (dat.s1.sub R hR)
    exact (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 h1).1
  have hS₀ : Fm.toFunctionFieldForm.restrictSubalgebra R₀ ∈ Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace (L.formSpace A.variety) Rd.ρs := by
    rw [dat.res]
    exact ⟨R₀, hR₀, rfl⟩
  have hdS : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates (Fm.toFunctionFieldForm.restrictSubalgebra R) (Fm.toFunctionFieldForm.restrictSubalgebra R₀) := dominates_restrictSubalgebra Fm.toFunctionFieldForm hd₀
  have hS₀loc : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra (Fm.toFunctionFieldForm.restrictSubalgebra R₀) := by
    obtain ⟨A1, -, h1, -⟩ := hV.pt hvarT hS₀
    exact (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 h1).1
  obtain ⟨Q, hbQ, -⟩ := hS₀
  have huniq : ∀ Q', Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.LiesOver (L.formSpace A.variety) Rd.ρs (Fm.toFunctionFieldForm.restrictSubalgebra R₀) Q' → Q' = Q :=
    fun Q' hQ' => Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.NormalizedClosureRestrictionProperties.liesOver_unique hV Rd.res hvarY hS₀loc hQ' hbQ
  have hQl : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra Q := by
    obtain ⟨A1, -, h1, -⟩ := hV.pt hvarY hbQ.1
    exact (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 h1).1
  have hv₀ : ¬ IsVertical g R₀ := fun h => hv (hd₀.2 h)
  have hQU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn Q L.uniformizerForm := by
    have hpQ : L.uniformizerForm ∈ Q := Q.algebraMap_mem (⟨L.subfieldUniformizer, L.lt.le⟩ : L.valuation.integer)
    have e1 : Rd.ρs ⟨L.uniformizerForm, hbQ.2.1 hpQ⟩ = Fm.toFunctionFieldForm.uniformizerForm := by
      have : (⟨L.uniformizerForm, hbQ.2.1 hpQ⟩ : L.restrictSubalgebra ξ) = algebraMap L.valuation.integer (L.restrictSubalgebra ξ) ⟨L.subfieldUniformizer, L.lt.le⟩ :=
        Subtype.ext rfl
      rw [this, AlgHom.commutes]
      rfl
    refine isUnitIn_of_isUnitIn_residueImage Rd.res hbQ.2.1 hQl (f := ⟨L.uniformizerForm, hbQ.2.1 hpQ⟩) hpQ ?_
    by_contra hcon
    have h1 : Rd.ρs ⟨L.uniformizerForm, hbQ.2.1 hpQ⟩ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Fm.toFunctionFieldForm.restrictSubalgebra R₀) :=
      hbQ.2.2.2 ⟨⟨⟨L.uniformizerForm, hbQ.2.1 hpQ⟩, hpQ, rfl⟩, hcon⟩
    rw [e1] at h1
    exact h1.2 (isUnitIn_uniformizerForm_of_not_isVertical Fm.toFunctionFieldForm hv₀)
  obtain ⟨A', c', d', yc, Wc, b, -, -, -, hcl⟩ := hcut Q hbQ.1 hbQ.2.1 hQU
  set f : Fin c → L.FormField := fun l => yc (b l) with hf
  have hfcl : Set.range f ⊆ Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal (L.restrictSubalgebra ξ) Q := by
    rw [hcl]
    exact Submodule.subset_span
  have hfN : ∀ l, f l ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra ξ) := fun l => (hfcl ⟨l, rfl⟩).2 hbQ.2.1
  obtain ⟨δ₀, hδ₀⟩ := exists_span_minors_eq_span_singleton (ρ := Rd.ρs) Rd.res hys f hfN (Fm.toFunctionFieldForm.restrictSubalgebra R₀)
  have hspan : Submodule.span (Fm.toFunctionFieldForm.restrictSubalgebra R₀) (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.conormalMinors Rd.ρs ys (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal (L.restrictSubalgebra ξ) Q)) =
      Submodule.span (Fm.toFunctionFieldForm.restrictSubalgebra R₀) {δ₀} := by
    rw [← hδ₀]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (CoefficientMinors.minors_mono hfcl))
    refine CoefficientMinors.minors_subset_span (ρ := Rd.ρs) Rd.res hys Q hbQ.2.1 (Fm.toFunctionFieldForm.restrictSubalgebra R₀)
      (fun q hq => hbQ.2.2.1 ⟨q, hq, rfl⟩) (Set.range f) ?_ ?_
    · rintro _ ⟨l, rfl⟩
      exact hfN l
    · rw [hcl]
      exact subset_rfl
  obtain ⟨e, he⟩ := exists_mulInvSpan_singleton_eq_span (Fm.toFunctionFieldForm.restrictSubalgebra R₀) δ₀
  refine ⟨e, ?_⟩
  rw [pullback_eq_span_of_dominates hV hvarT _ (by rw [dat.res]; exact ⟨R₀, hR₀, rfl⟩) hloc hdS, minorsIdeal_eq_mulInvSpan_conormalMinors ys hbQ huniq]
  have e2 : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.mulInvSpan (Fm.toFunctionFieldForm.restrictSubalgebra R₀) (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.conormalMinors Rd.ρs ys (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal (L.restrictSubalgebra ξ) Q)) =
      (Submodule.span (Fm.toFunctionFieldForm.restrictSubalgebra R₀) {e} : Set Rd.KT) := by
    rw [← he]
    exact CoefficientMinors.invProd_congr (Fm.toFunctionFieldForm.restrictSubalgebra R₀) hspan
  rw [e2]
  exact congrArg (fun M : Submodule (Fm.toFunctionFieldForm.restrictSubalgebra R) Rd.KT => (M : Set Rd.KT)) (span_span_of_le hdS.1 {e})

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
