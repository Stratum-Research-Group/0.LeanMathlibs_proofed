import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingActionLaws
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftAction
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
open MvPolynomial
open IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianShiftAction
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction hiding StandingHypotheses startingAction startingAction_add startingAction_algEquiv_comp isIsometricPoint_startingAction hasSameLeadingTerms_startingAction isStartingAction_startingAction startingAction_apply_u eq_startingAction_of_isStartingAction startingAction_zero le_sup_adjoin_simple isIsometricPoint_iff mem_sup_adjoin_simple norm_add_le_one
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
universe u

variable {k κ : Type u} [Field k] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k (OfResidueField κ)]
  {K : IntermediateField k (OfResidueField κ)} {C : ValuationChart (normValuation (OfResidueField κ)) K} {j : Fin C.c}
  {r : ℝ≥0} {u : OfResidueField κ}
  {P : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)) →ₐ[k] OfResidueField κ} {s t : OfResidueField κ}

theorem hasSameLeadingTerms_shiftAction (H : StandingHypotheses C j r u) (hP : IsIsometricPoint (restrictValuation (normValuation (OfResidueField κ)) (K ⊔ k⟮u⟯)) P)
    (hs : ‖s‖ ≤ 1) : HasSameLeadingTerms P (shiftAction (C := C) (j := j) (r := r) P s) :=
  (shiftAction_isShiftFixingAdjoined_and_hasSameLeadingTerms H hP hs).2

theorem isIsometricPoint_shiftAction (H : StandingHypotheses C j r u) (hP : IsIsometricPoint (restrictValuation (normValuation (OfResidueField κ)) (K ⊔ k⟮u⟯)) P)
    (hs : ‖s‖ ≤ 1) :
    IsIsometricPoint (restrictValuation (normValuation (OfResidueField κ)) (K ⊔ k⟮u⟯)) (shiftAction (C := C) (j := j) (r := r) P s) :=
  isIsometricPoint_restrictValuation_iff.2 fun f => by rw [(hasSameLeadingTerms_shiftAction H hP hs).norm_eq, isIsometricPoint_restrictValuation_iff.1 hP]

theorem shiftAction_generator (H : StandingHypotheses C j r u) (hP : IsIsometricPoint (restrictValuation (normValuation (OfResidueField κ)) (K ⊔ k⟮u⟯)) P)
    (hs : ‖s‖ ≤ 1) :
    shiftAction (C := C) (j := j) (r := r) P s ⟨u, mem_sup_adjoin_simple u⟩ = P ⟨u, mem_sup_adjoin_simple u⟩ :=
  (shiftAction_isShiftFixingAdjoined_and_hasSameLeadingTerms H hP hs).1.2

variable [IsAlgClosed (OfResidueField κ)]

theorem shiftAction_zero (H : StandingHypotheses C j r u) (hP : IsIsometricPoint (restrictValuation (normValuation (OfResidueField κ)) (K ⊔ k⟮u⟯)) P) :
    shiftAction (C := C) (j := j) (r := r) P 0 = P := by
  refine (eq_shiftAction_of_isShiftFixingAdjoined H hP (by simp) ⟨⟨fun f _ => by simp, fun i f _ => ?_⟩, rfl⟩).symm
  simp

theorem norm_add_le_one {s t : OfResidueField κ} (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1) : ‖s + t‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hs ht)

theorem shiftAction_add (H : StandingHypotheses C j r u) (hP : IsIsometricPoint (restrictValuation (normValuation (OfResidueField κ)) (K ⊔ k⟮u⟯)) P)
    (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1) :
    shiftAction (C := C) (j := j) (r := r) (shiftAction (C := C) (j := j) (r := r) P t) s =
      shiftAction (C := C) (j := j) (r := r) P (s + t) := by
  have h1 := (shiftAction_isShiftFixingAdjoined_and_hasSameLeadingTerms H hP ht).1
  have hQ := isIsometricPoint_shiftAction H hP ht
  have h2 := (shiftAction_isShiftFixingAdjoined_and_hasSameLeadingTerms H hQ hs).1
  refine eq_shiftAction_of_isShiftFixingAdjoined H hP (norm_add_le_one hs ht) ⟨⟨fun f hf => ?_, fun i f hf => ?_⟩, ?_⟩
  · exact norm_sub_lt_of_lt_of_lt (h2.1.1 f hf) (h1.1.1 f hf)
  · rw [AlgHom.comp_apply, ← AlgHom.comp_apply _ (IntermediateField.inclusion (le_sup_adjoin_simple u)),
      h2.1.2 i f hf, AlgHom.comp_apply, ← AlgHom.comp_apply _ (IntermediateField.inclusion (le_sup_adjoin_simple u)),
      h1.1.2 i f hf, h1.2]
    split_ifs <;> ring
  · rw [h2.2, h1.2]

theorem shiftAction_comp_algEquiv (H : StandingHypotheses C j r u) (hP : IsIsometricPoint (restrictValuation (normValuation (OfResidueField κ)) (K ⊔ k⟮u⟯)) P)
    (hs : ‖s‖ ≤ 1) (g : OfResidueField κ ≃ₐ[k] OfResidueField κ) (hg : ∀ z, ‖g z‖ = ‖z‖) :
    shiftAction (C := C) (j := j) (r := r) ((g : OfResidueField κ →ₐ[k] OfResidueField κ).comp P) (g s) =
      (g : OfResidueField κ →ₐ[k] OfResidueField κ).comp (shiftAction (C := C) (j := j) (r := r) P s) := by
  have h1 := (shiftAction_isShiftFixingAdjoined_and_hasSameLeadingTerms H hP hs).1
  have hgP : IsIsometricPoint (restrictValuation (normValuation (OfResidueField κ)) (K ⊔ k⟮u⟯)) ((g : OfResidueField κ →ₐ[k] OfResidueField κ).comp P) :=
    isIsometricPoint_restrictValuation_iff.2 fun f => by rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hg, isIsometricPoint_restrictValuation_iff.1 hP]
  refine (eq_shiftAction_of_isShiftFixingAdjoined H hgP (by rwa [hg]) ⟨⟨fun f hf => ?_, fun i f hf => ?_⟩, ?_⟩).symm
  · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    rw [← map_sub, hg]
    exact h1.1.1 f hf
  · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    have := h1.1.2 i f hf
    simp only [AlgHom.comp_apply] at this
    rw [this, map_add]
    split_ifs <;> simp
  · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    rw [h1.2]

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianShiftAction
