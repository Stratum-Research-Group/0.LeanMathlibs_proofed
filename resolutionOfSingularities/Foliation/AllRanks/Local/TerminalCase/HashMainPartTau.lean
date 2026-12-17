import Foliation.AllRanks.Local.TerminalCase.FrameDerivationExpansion
import Foliation.Curves.Local.Derivations.DerivationsOnTranscendenceBasis
import Foliation.Curves.Local.Derivations.RelativeAlgebraicClosure
import Foliation.CodimOne.CurvesInputs.TowerCoordinatesAlgebraicallyIndependent
import Foliation.CodimOne.CurvesInputs.LiftedDerivationsAndOmegaPartials
import Foliation.CodimOne.CurvesInputs.ChartRingMembership
import Foliation.AllRanks.Local.RuleLists.ExpansionFormulaCoefficients
import Foliation.Curves.Local.BoundedCase.NormalisationAndCases

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.LocalToGlobal StrictHenselianSetting Foliation.AllRanks.Local.DenseDecomposition DenseDecomposition Local.Statement Statement GradedData RuleLists Foliation.Statement

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

noncomputable def derivationTauPart (S : StrictHenselianSetting k Ω E) (X : Derivation k E E) (Mv : Fin S.dim → ℝ) : Derivation k E E :=
  ∑ p, S.residueEvalInv (S.residueEval (Statement.derivCoordCoeff S X p)) • S.coordDerivationScaled Mv p

section Tau
variable (hS : S.IsStandardRings) (hL1 : CoefficientFieldLifts S) (hDer : DualDerivationsExist S)
include hS hL1 hDer

theorem derivationTauPart_lifts {X : Derivation k E E} (hfp : ∀ p, Statement.derivCoordCoeff S X p ∈ S.strictHenselization) {Mv : Fin S.dim → ℝ}
    (hMG : ∀ i, Mv i ∈ divisibleValueGroup S.residueField) :
    ∀ h ∈ S.liftFieldAlgClosure, derivationTauPart S X Mv h ∈ S.liftFieldAlgClosure ∧ S.residueEval (derivationTauPart S X Mv h) = derivationToFun (Statement.residueDerivation S X) (S.residueEval h) := by
  intro h hh
  have hfK : ∀ p, S.residueEval (Statement.derivCoordCoeff S X p) ∈ algClosureInCompletion S.residueField := fun p => hS.residueEval_mem _ (hfp p)
  have hτ : ∀ p, S.coordDerivationScaled Mv p h ∈ S.liftFieldAlgClosure ∧ S.residueEval (S.coordDerivationScaled Mv p h) = derivationToFun (S.coordDerivation p) (S.residueEval h) :=
    fun p => (ExpansionFormula.coordDerivationScaled_actsViaResidueEval_and_apply_omega hS hL1 hDer hMG p).1 h hh
  have hup : ∀ p, S.residueEvalInv (S.residueEval (Statement.derivCoordCoeff S X p)) ∈ S.liftFieldAlgClosure := fun p => (ExpansionFormula.lift_mem_liftFieldAlgClosure_and_eval_lift hS hL1 (hfK p)).1
  have hterm : ∀ p, S.residueEvalInv (S.residueEval (Statement.derivCoordCoeff S X p)) * S.coordDerivationScaled Mv p h ∈ S.liftFieldAlgClosure := fun p =>
    ExpansionFormula.mul_mem_liftFieldAlgClosure hS hL1 (hup p) (hτ p).1
  have hval : derivationTauPart S X Mv h = ∑ p, S.residueEvalInv (S.residueEval (Statement.derivCoordCoeff S X p)) * S.coordDerivationScaled Mv p h := by
    unfold derivationTauPart; rw [Curves.LocalToGlobal.derivation_finsetSum_apply]; simp only [Derivation.smul_apply, smul_eq_mul]
  obtain ⟨L, hL⟩ := ExpansionFormula.exists_intermediateField_eq_liftFieldAlgClosure hS hL1
  refine ⟨?_, ?_⟩
  · rw [hval]
    have : (∑ p, S.residueEvalInv (S.residueEval (Statement.derivCoordCoeff S X p)) * S.coordDerivationScaled Mv p h) ∈ (L : Set E) :=
      L.sum_mem fun p _ => by have := hterm p; rw [← hL] at this; exact this
    rwa [hL] at this
  · rw [hval, ExpansionFormula.eval_sum hS _ _ fun p _ => (hterm p).1]
    have hevh : S.residueEval h ∈ algClosureInCompletion S.residueField := hS.residueEval_mem _ hh.1
    unfold Statement.residueDerivation
    rw [derivationToFun_sum_smul _ _ _ hevh]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hS.residueEval_mul _ (hup p).1 _ (hτ p).1.1, (ExpansionFormula.lift_mem_liftFieldAlgClosure_and_eval_lift hS hL1 (hfK p)).2, (hτ p).2]
    congr 1
    unfold Curves.Local.BoundedCase.toAlgClosureInCompletion; rw [dif_pos (hfK p)]

theorem derivationTauPart_omega (X : Derivation k E E) {Mv : Fin S.dim → ℝ} (hMG : ∀ i, Mv i ∈ divisibleValueGroup S.residueField) (i : Fin S.dim) :
    derivationTauPart S X Mv (S.scaledParam Mv i) = 0 := by
  unfold derivationTauPart
  rw [Curves.LocalToGlobal.derivation_finsetSum_apply]
  simp [(ExpansionFormula.coordDerivationScaled_actsViaResidueEval_and_apply_omega hS hL1 hDer hMG _).2 i]

theorem residueDerivation_eq_of_coord {X : Derivation k E E} (D : Derivation k (algClosureInCompletion S.residueField) (algClosureInCompletion S.residueField))
    (hD : ∀ p, derivationToFun D (S.residueCoord p) = S.residueEval (Statement.derivCoordCoeff S X p) * frameSelfFactor S p) (hfp : ∀ p, Statement.derivCoordCoeff S X p ∈ S.strictHenselization) :
    Statement.residueDerivation S X = D := by
  haveI : CharZero k := hS.charZero
  have hcK : ∀ p, S.residueCoord p ∈ algClosureInCompletion S.residueField := fun p => ExpansionFormula.residueCoord_mem_algebraicClosure hS p
  refine derivation_ext_of_isAlgebraic_adjoin (algClosureInCompletion S.residueField) hcK (relAlgClosure_relAlgClosure_le S.residueField)
    (ka_le_relAlgClosure_adjoin_residueCoord_of_isStdRg hS) _ _ fun p => ?_
  apply Subtype.ext
  have hfK : ∀ p, S.residueEval (Statement.derivCoordCoeff S X p) ∈ algClosureInCompletion S.residueField := fun p => hS.residueEval_mem _ (hfp p)
  have h2 : ((D ⟨S.residueCoord p, hcK p⟩ : algClosureInCompletion S.residueField) : Ω) = S.residueEval (Statement.derivCoordCoeff S X p) * frameSelfFactor S p := by
    rw [← Curves.Local.BoundedCase.derivationToFun_apply_of_mem D (hcK p)]; exact hD p
  rw [h2]
  unfold Statement.residueDerivation
  rw [Curves.LocalToGlobal.derivation_finsetSum_apply]
  simp only [Derivation.smul_apply, smul_eq_mul, IntermediateField.coe_sum, IntermediateField.coe_mul]
  rw [Finset.sum_eq_single p]
  · rw [hDer.1 p p ⟨_, hcK p⟩ rfl, if_pos rfl]
    unfold Curves.Local.BoundedCase.toAlgClosureInCompletion; rw [dif_pos (hfK p)]
    rfl
  · intro p' _ hp'
    rw [hDer.1 p' p ⟨_, hcK p⟩ rfl, if_neg hp', mul_zero]
  · intro hp; exact absurd (Finset.mem_univ p) hp

end Tau

end Foliation.AllRanks.Local.TerminalCase
