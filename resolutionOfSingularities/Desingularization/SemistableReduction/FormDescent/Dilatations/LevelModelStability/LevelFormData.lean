import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LevelFormData
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.EventuallyFormModel
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.EtaleHorizontalCut
open scoped BigOperators NNReal

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

universe u

def ResidueFormEventuallyContains {kk : Type u} [Field kk] (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (c : ℕ) (D : NormalizedResidueFrame A ξ c) (L₁ : FunctionFieldForm g D.K'), Nonempty (FunctionFieldForm g A.K) →
    EventuallyLarge fun L : FunctionFieldForm g A.K => ∀ (Rd : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LevelResidueField A ξ L) (Fm : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.ResidueFieldForm D L Rd), L₁ ≤ Fm.toFunctionFieldForm

structure LevelFormData {kk : Type u} [Field kk] {g : RankOneBase kk} [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {ξ : Subalgebra g.vE.integer A.K} {c : ℕ} (D : NormalizedResidueFrame A ξ c)
    (a₁ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE D.K') (L : FunctionFieldForm g A.K) (Rd : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LevelResidueField A ξ L) (Fm : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.ResidueFieldForm D L Rd) where
  sp : FormModel L A.variety
  sT : FormModel Fm.toFunctionFieldForm D.F'.X
  s1 : FormModel Fm.toFunctionFieldForm (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup D.F'.X a₁)
  ptT : sT.VerticalPointsBijective
  pt1 : s1.VerticalPointsBijective
  res : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace (L.formSpace A.variety) Rd.ρs = Fm.toFunctionFieldForm.formSpace D.F'.X

def PrincipalMinorIdealAtVerticalPoints {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (c : ℕ) (D : NormalizedResidueFrame A ξ c) (a₁ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE D.K'), BlowupFormHypotheses A ξ c D a₁ →
    ∀ (L : FunctionFieldForm g A.K) (Rd : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LevelResidueField A ξ L) (Fm : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.ResidueFieldForm D L Rd), _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LevelFormData D a₁ L Rd Fm → ∀ ys : Fin c → L.FormField, Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsMinimalGeneratingSystem (L.restrictSubalgebra ξ) ys →
      ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup D.F'.X a₁, IsVertical g R →
        Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsPrincipalAt (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace (L.formSpace A.variety) Rd.ρs) (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.minorsIdeal (L.formSpace A.variety) Rd.ρs ys)) (Fm.toFunctionFieldForm.restrictSubalgebra R)

def PrincipalMinorIdealAtHorizontalPoints {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (c : ℕ) (D : NormalizedResidueFrame A ξ c) (a₁ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE D.K'), BlowupFormHypotheses A ξ c D a₁ →
    ∀ (L : FunctionFieldForm g A.K) (Rd : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LevelResidueField A ξ L) (Fm : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.ResidueFieldForm D L Rd), _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LevelFormData D a₁ L Rd Fm → ∀ ys : Fin c → L.FormField, Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsMinimalGeneratingSystem (L.restrictSubalgebra ξ) ys →
      (∀ R ∈ L.formSpace A.variety, R ≤ L.restrictSubalgebra ξ → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R L.uniformizerForm → Desingularization.SemistableReduction.LevelIdeals.IsEtaleCutAt L.uniformizerIdeal (L.formSpace A.variety) (L.restrictSubalgebra ξ) R c) →
      ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup D.F'.X a₁, ¬ IsVertical g R →
        Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsPrincipalAt (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.restrictedSpace (L.formSpace A.variety) Rd.ρs) (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.minorsIdeal (L.formSpace A.variety) Rd.ρs ys)) (Fm.toFunctionFieldForm.restrictSubalgebra R)

theorem eventuallyPrincipalMinorsIdealOnForm_of_vertical_horizontal {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] (hd : FieldFormsDirected.{u}) (hP : FormModelVerticalPointsBijective.{u})
    (hResidueFormContains : ResidueFormEventuallyContains g) (hRF : EventuallyResidueSpaceEqForm g) (hCut : EventuallyEtaleHorizontalCutAtLevel g) (hV : PrincipalMinorIdealAtVerticalPoints g) (hH : PrincipalMinorIdealAtHorizontalPoints g) : EventuallyPrincipalMinorsIdealOnForm g := by
  intro A ξ c D a₁ hin
  have dir := (hd kk g A.K).1
  have hRF' := hRF A ξ c D a₁ hin
  have hne : Nonempty (FunctionFieldForm g A.K) := ⟨hRF'.choose⟩
  by_cases hneT : Nonempty (FunctionFieldForm g D.K')
  · have dirT := (hd kk g D.K').1
    obtain ⟨L₁, hL₁⟩ := EventuallyLarge.and dirT (eventuallyLarge_nonempty_formModel D.F'.X D.F'.var hneT) (eventuallyLarge_nonempty_formModel _ hin.var hneT)
    obtain ⟨L₀, hL₀⟩ := EventuallyLarge.and dir hRF' (EventuallyLarge.and dir (eventuallyLarge_nonempty_formModel A.variety A.F.var hne) (EventuallyLarge.and dir (hResidueFormContains A ξ c D L₁ hne)
      (hCut A ξ c hin.noM hin.mem hin.ne hin.hor hin.pos hin.cut)))
    refine ⟨L₀, fun L hL Rd Fm ys hys T hT => ?_⟩
    obtain ⟨k1, ⟨sp⟩, k3, k4⟩ := hL₀ L hL
    obtain ⟨⟨sT⟩, ⟨s1⟩⟩ := hL₁ Fm.toFunctionFieldForm (k3 Rd Fm)
    have dat : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LevelFormData D a₁ L Rd Fm :=
      ⟨sp, sT, s1, hP kk g D.K' _ Fm.toFunctionFieldForm sT D.F'.var, hP kk g D.K' _ Fm.toFunctionFieldForm s1 hin.var, k1 Rd Fm⟩
    obtain ⟨R, hR, rfl⟩ := hT
    by_cases hv : IsVertical g R
    · exact hV A ξ c D a₁ hin L Rd Fm dat ys hys R hR hv
    · exact hH A ξ c D a₁ hin L Rd Fm dat ys hys k4 R hR hv
  · exact ⟨hRF'.choose, fun L _ Rd Fm => (hneT ⟨Fm.toFunctionFieldForm⟩).elim⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
