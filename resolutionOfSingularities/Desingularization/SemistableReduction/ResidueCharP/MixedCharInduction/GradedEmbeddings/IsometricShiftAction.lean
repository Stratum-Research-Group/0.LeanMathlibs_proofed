import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.IsometricStartingAction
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
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftActionInverse
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.AdjoinParams
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
open MvPolynomial
open IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianShiftAction
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction hiding ParamPolyRing StandingHypotheses maxIdealExtension startingAction exists_isometric_algEquiv_eq_startingAction exists_extension_startingAction_fixing_params algEquiv_symm_eq_startingAction_neg symm_comp_val_eq_of_eq_startingAction sup_adjoin_le_adjoinParams image_henselization_subset param_mem_adjoinParams_sup apply_mem_henselization
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
universe u

variable {k κ : Type u} [Field k] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k (OfResidueField κ)] [IsAlgClosed (OfResidueField κ)]
  {K : IntermediateField k (OfResidueField κ)} {Ch : ValuationChart (normValuation (OfResidueField κ)) K} {j : Fin Ch.c} {r : ℝ≥0}
  {u : OfResidueField κ} {θ : OfResidueField κ} {G : Polynomial (OfResidueField κ)}
  {N : ℕ} {a : Fin N → OfResidueField κ}

theorem exists_isometric_algEquiv_shiftAction (hBig : IsLargeExtension k (OfResidueField κ)) (hHenselizationIsImmediateField : HenselianValuations.HenselizationIsImmediateField k (OfResidueField κ) (normValuation (OfResidueField κ)))
    (hHF : ValuationChartsAndHenselization.HenselizationProperties k (OfResidueField κ) (normValuation (OfResidueField κ))) (H : StandingHypotheses Ch j r u)
    (hstd : Ch.IsStandardEtalePresentation θ G)
    (hS : ExistsUniqueHenselSolution (ValuationRingPoly K u) (OfResidueField κ) (maximalExtendedIdeal K u)) (ha : IsGaussTuple (normValuation (OfResidueField κ)) K.val a 1)
    (hu : IsGaussTuple (normValuation (OfResidueField κ)) (adjoinParams K a).val ![u] (fun _ => r))
    (hfin : Algebra.trdeg k (adjoinParams (K ⊔ k⟮u⟯) a) < Cardinal.aleph0) (j₀ : Fin N) :
    ∃ g : OfResidueField κ ≃ₐ[k] OfResidueField κ, (∀ z, ‖g z‖ = ‖z‖) ∧ (∀ i, g (a i) = a i) ∧
      g '' henselization (normValuation (OfResidueField κ)) (adjoinParams (K ⊔ k⟮u⟯) a) = henselization (normValuation (OfResidueField κ)) (adjoinParams (K ⊔ k⟮u⟯) a) ∧
      (∀ x : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)),
        g x = shiftAction (C := Ch) (j := j) (r := r) (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)).val
          (1 * a j₀) x) ∧
      (∀ x : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)),
        g.symm x = shiftAction (C := Ch) (j := j) (r := r) (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)).val
          (-1 * a j₀) x) := by
  have haj : ‖a j₀‖ = 1 := by
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) (ha.1 j₀)
    simpa [normValuation_apply] using this
  have hsp : ‖(1 : OfResidueField κ) * a j₀‖ ≤ 1 := by rw [one_mul, haj]
  have hsm : ‖(-1 : OfResidueField κ) * a j₀‖ ≤ 1 := by rw [norm_mul, norm_neg, norm_one, one_mul, haj]
  obtain ⟨ψ, hψ1, hψ2, hψ3, -⟩ := exists_algHom_extending_shiftAction (Ch := Ch) (j := j) H ha hu hsp
  obtain ⟨ψm, hψm1, hψm2, -, -⟩ := exists_algHom_extending_shiftAction (Ch := Ch) (j := j) H ha hu hsm
  obtain ⟨g, hg1, hg2⟩ := hBig.ext (adjoinParams (K ⊔ k⟮u⟯) a) hfin ψ hψ3
  have hgK : ∀ x : (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)),
      g x = shiftAction (C := Ch) (j := j) (r := r) (K ⊔ k⟮u⟯ : IntermediateField k (OfResidueField κ)).val
        (1 * a j₀) x := fun x => by
    have e1 := hg2 (IntermediateField.inclusion (sup_adjoin_le_adjoinParams K u a) x)
    rw [IntermediateField.coe_inclusion] at e1
    exact e1.trans (hψ1 x)
  have hga : ∀ i, g (a i) = a i := fun i => (hg2 ⟨a i, param_mem_adjoinParams_sup K u a i⟩).trans (hψ2 i)
  have hgsK := symm_apply_eq_shiftAction_neg H haj.le g hg1 (hga j₀) hgK
  have hgsa : ∀ i, g.symm (a i) = a i := fun i => by
    rw [← hga i, AlgEquiv.symm_apply_apply, hga]
  have hgsL := symm_comp_val_adjoinParams_eq H hsm g hgsK hgsa ψm hψm1 hψm2
  have hgL : ∀ x ∈ adjoinParams (K ⊔ k⟮u⟯) a, g x ∈ henselization (normValuation (OfResidueField κ)) (adjoinParams (K ⊔ k⟮u⟯) a) :=
    fun x hx => by
      have e1 := hg2 ⟨x, hx⟩
      have e2 := algHom_mem_henselization_of_shiftAction hHenselizationIsImmediateField hHF H (Or.inl rfl) hstd hS (param_mem_adjoinParams_sup K u a j₀) haj.le ψ hψ1 hψ2
        ⟨x, hx⟩
      rw [← e1] at e2
      exact e2
  have hgsL' : ∀ x ∈ adjoinParams (K ⊔ k⟮u⟯) a, g.symm x ∈ henselization (normValuation (OfResidueField κ)) (adjoinParams (K ⊔ k⟮u⟯) a) :=
    fun x hx => by
      have e1 := congrArg (fun φ : adjoinParams (K ⊔ k⟮u⟯) a →ₐ[k] OfResidueField κ => φ ⟨x, hx⟩) hgsL
      have e2 := algHom_mem_henselization_of_shiftAction hHenselizationIsImmediateField hHF H (Or.inr rfl) hstd hS (param_mem_adjoinParams_sup K u a j₀) haj.le ψm hψm1
        hψm2 ⟨x, hx⟩
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, IntermediateField.coe_val] at e1
      rw [← e1] at e2
      exact e2
  have hgs1 : ∀ z, ‖g.symm z‖ = ‖z‖ := fun z => by
    rw [← hg1 (g.symm z), AlgEquiv.apply_symm_apply]
  refine ⟨g, hg1, hga, Set.Subset.antisymm (image_henselization_subset hHenselizationIsImmediateField g hg1 _ hgL) fun y hy => ?_, hgK, hgsK⟩
  exact ⟨g.symm y, image_henselization_subset hHenselizationIsImmediateField g.symm hgs1 _ hgsL' ⟨y, hy, rfl⟩, by simp⟩

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianShiftAction
