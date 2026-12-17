import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingActionInverse
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftAction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ChartPolynomialRing
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianAction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ThetaCoordinate
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselizationImage
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftActionHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftActionLaws
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianActionSubring
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussTupleMul
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.AdjoinParams
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
open MvPolynomial
open IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianShiftAction
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction hiding StandingHypotheses startingAction startingAction_add startingAction_algEquiv_comp startingAction_apply_u startingAction_zero algEquiv_symm_eq_startingAction_neg symm_comp_val_eq_of_eq_startingAction le_sup_adjoin_simple le_adjoinParams sup_adjoin_le_adjoinParams adjoinParams_le_adjoinParams_sup adjoinParams_sup_le_sup_adjoin param_mem_adjoinParams_sup param_mem_adjoinParams mem_sup_adjoin_simple u_mem_adjoinParams_sup isIsometricPoint_adjoinValuation_val
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
universe u

variable {k κ : Type u} [Field k] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k (OfResidueField κ)] [IsAlgClosed (OfResidueField κ)]
  {K : IntermediateField k (OfResidueField κ)} {Ch : ValuationChart (normValuation (OfResidueField κ)) K} {j : Fin Ch.c} {r : ℝ≥0}
  {u : OfResidueField κ} {N : ℕ} {a : Fin N → OfResidueField κ}

theorem symm_apply_eq_shiftAction_neg (H : StandingHypotheses Ch j r u) {b : OfResidueField κ} (hb : ‖b‖ ≤ 1) (g : OfResidueField κ ≃ₐ[k] OfResidueField κ)
    (hg1 : ∀ z, ‖g z‖ = ‖z‖) (hgb : g b = b)
    (hgK : ∀ x : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)),
      g x = shiftAction (C := Ch) (j := j) (r := r) (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)).val (1 * b) x)
    (x : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ))) :
    g.symm x = shiftAction (C := Ch) (j := j) (r := r) (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)).val (-1 * b) x := by
  have hsp : ‖(1 : OfResidueField κ) * b‖ ≤ 1 := by rwa [one_mul]
  have hsm : ‖(-1 : OfResidueField κ) * b‖ ≤ 1 := by rwa [norm_mul, norm_neg, norm_one, one_mul]
  have hcomp : (g : OfResidueField κ →ₐ[k] OfResidueField κ).comp (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)).val =
      shiftAction (C := Ch) (j := j) (r := r) (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)).val (1 * b) :=
    AlgHom.ext hgK
  have e1 := shiftAction_comp_algEquiv (C := Ch) (j := j) (r := r) H isIsometricPoint_val hsm g hg1
  have e2 : g (-1 * b) = -1 * b := by rw [map_mul, map_neg, map_one, hgb]
  rw [hcomp, e2, shiftAction_add H isIsometricPoint_val hsm hsp, show (-1 : OfResidueField κ) * b + 1 * b = 0 by ring,
    shiftAction_zero H isIsometricPoint_val] at e1
  have e3 := congrArg (fun φ : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)) →ₐ[k] OfResidueField κ => φ x) e1
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, IntermediateField.coe_val] at e3
  rw [e3, AlgEquiv.symm_apply_apply]

theorem symm_comp_val_adjoinParams_eq (H : StandingHypotheses Ch j r u) {s : OfResidueField κ} (hs : ‖s‖ ≤ 1) (g : OfResidueField κ ≃ₐ[k] OfResidueField κ)
    (hgsK : ∀ x : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)),
      g.symm x = shiftAction (C := Ch) (j := j) (r := r) (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)).val s x)
    (hgsa : ∀ i, g.symm (a i) = a i) (ψm : adjoinParams (K ⊔ k⟮u⟯) a →ₐ[k] OfResidueField κ)
    (hψm1 : ∀ x, ψm (IntermediateField.inclusion (sup_adjoin_le_adjoinParams K u a) x) =
      shiftAction (C := Ch) (j := j) (r := r) (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)).val s x)
    (hψm2 : ∀ i, ψm ⟨a i, param_mem_adjoinParams_sup K u a i⟩ = a i) :
    (g.symm : OfResidueField κ →ₐ[k] OfResidueField κ).comp (adjoinParams (K ⊔ k⟮u⟯) a).val = ψm := by
  have hgsu : g.symm u = u := (hgsK ⟨u, mem_sup_adjoin_simple u⟩).trans (shiftAction_generator H isIsometricPoint_val hs)
  refine ext_of_eq_on_tuple (adjoinParams_le_adjoinParams_sup K u a) (generator_mem_adjoinParams_sup K u a) (adjoinParams_sup_le_sup_adjoin K u a) (fun x => ?_) (fun i => ?_)
  · have h0 : ((g.symm : OfResidueField κ →ₐ[k] OfResidueField κ).comp (adjoinParams (K ⊔ k⟮u⟯) a).val).comp
        (IntermediateField.inclusion (adjoinParams_le_adjoinParams_sup K u a)) = ψm.comp (IntermediateField.inclusion (adjoinParams_le_adjoinParams_sup K u a)) := by
      refine ext_of_eq_on_tuple (le_adjoinParams K a) (param_mem_adjoinParams K a) le_rfl (fun y => ?_) (fun i => ?_)
      · have e4 := hψm1 (IntermediateField.inclusion (le_sup_adjoin_simple u) y)
        have e5 := hgsK (IntermediateField.inclusion (le_sup_adjoin_simple u) y)
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, IntermediateField.coe_val,
          IntermediateField.coe_inclusion] at e4 e5 ⊢
        rw [← e4] at e5
        exact e5
      · have e4 := hψm2 i
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, IntermediateField.coe_val,
          IntermediateField.coe_inclusion] at e4 ⊢
        exact (hgsa i).trans e4.symm
    exact congrArg (fun φ : adjoinParams K a →ₐ[k] OfResidueField κ => φ x) h0
  · rw [Subsingleton.elim i 0]
    have e4 := hψm1 ⟨u, mem_sup_adjoin_simple u⟩
    rw [shiftAction_generator H isIsometricPoint_val hs] at e4
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, IntermediateField.coe_val] at e4 ⊢
    exact hgsu.trans e4.symm

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianShiftAction
