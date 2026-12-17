import Foliation.AllRanks.Local.TerminalCase.HashMainPartTau

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.LocalToGlobal StrictHenselianSetting Foliation.AllRanks.Local.DenseDecomposition DenseDecomposition Local.Statement Statement GradedData RuleLists Foliation.Statement

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

section Hash
variable (hS : S.IsStandardRings) (hL1 : CoefficientFieldLifts S) (hDer : DualDerivationsExist S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hD5 : ChartScaledHenselizationIsRegular S)
  {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {Mv : Fin S.dim → ℝ} (hMG : ∀ i, Mv i ∈ divisibleValueGroup S.residueField)
  (hML : ∀ i, Mv i ∈ c.lattice)
include hS hL1 hDer h7 hD5 hc hMG hML

theorem derivationTauPart_mem_lam {X : Derivation k E E} (hfp : ∀ p, Statement.derivCoordCoeff S X p ∈ S.strictHenselization)
    (θ : Derivation k (S.extendedTower.stageField S.frame S.extendedTower.numBlocks) (S.extendedTower.stageField S.frame S.extendedTower.numBlocks)) (hθ : θ ∈ c.logDerivations)
    (hθX : ∀ a ∈ algClosureInCompletion S.residueField, derivationToFun θ a = derivationToFun (Statement.residueDerivation S X) a) :
    derivationTauPart S X Mv ∈ S.chartLogDerivations c Mv ∧ CodimOne.CurvesInputs.IsLiftOfResidueMap S (derivationTauPart S X Mv) (derivationToFun θ) := by
  have hD : CodimOne.CurvesInputs.IsLiftOfResidueMap S (derivationTauPart S X Mv) (derivationToFun θ) := fun h hh => by
    obtain ⟨h1, h2⟩ := derivationTauPart_lifts hS hL1 hDer hfp hMG h hh
    exact ⟨h1, h2.trans (hθX _ (hS.residueEval_mem _ hh.1)).symm⟩
  refine ⟨CodimOne.CurvesInputs.mem_logDerivations_R_of_isLiftOfResidueMap hS h7 hc hL1 hD hθ Mv (derivationTauPart_omega hS hL1 hDer X hMG) ?_, hD⟩
  exact ExpansionFormula.derivation_mapsTo_chartRing hS hL1 hDer h7 hD5 hc hMG hML _
    (fun x hx => DerivationFormula.chartRing_subset_R c Mv (CodimOne.CurvesInputs.apply_mem_chartRing_of_isLiftOfResidueMap hS h7 hc hL1 hD hθ hx))
    (fun j => by rw [derivationTauPart_omega hS hL1 hDer X hMG]; exact zero_mem _)

theorem principalPart_mem_lam {X : Derivation k E E} (hfp : ∀ p, Statement.derivCoordCoeff S X p ∈ S.strictHenselization) (Bco : Fin S.dim → Fin S.dim → E)
    (θ : Derivation k (S.extendedTower.stageField S.frame S.extendedTower.numBlocks) (S.extendedTower.stageField S.frame S.extendedTower.numBlocks)) (hθ : θ ∈ c.logDerivations)
    (hθX : ∀ a ∈ algClosureInCompletion S.residueField, derivationToFun θ a = derivationToFun (Statement.residueDerivation S X) a)
    (hI : ∀ i : Fin S.dim, (i : ℕ) < S.numRoots → S.residueEvalInv (Statement.derivParamLogResidue S X i) - S.residueEvalInv (Statement.monomialLogDerivative S X (Mv i)) ∈ S.chartScaledHenselization c Mv)
    (hCl : ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → S.liftedMonomial (-(Mv l)) * S.residueEvalInv (Statement.derivParamResidue S X l) +
        (∑ l' : Fin S.dim, if S.numRoots ≤ (l' : ℕ) then S.liftedMonomial (Mv l' - Mv l) * Bco l l' * S.scaledParam Mv l' else 0) -
        S.residueEvalInv (Statement.monomialLogDerivative S X (Mv l)) * S.scaledParam Mv l ∈ S.chartScaledHenselization c Mv) :
    principalPart S X Bco Mv ∈ S.chartLogDerivations c Mv := by
  obtain ⟨hτ, -⟩ := derivationTauPart_mem_lam hS hL1 hDer h7 hD5 hc hMG hML hfp θ hθ hθX
  unfold principalPart
  refine DerivationFormula.add_mem_logDerivations (DerivationFormula.add_mem_logDerivations hτ ?_) ?_
  · refine DerivationFormula.sum_mem_logDerivations _ _ fun i _ => ?_
    split_ifs with hi
    · rw [mul_smul]
      exact DerivationFormula.smul_mem_logDerivations (hI i hi) (ExpansionFormula.omega_smul_scaledParamDerivation_mem_chartLogDerivations hS hL1 hDer h7 hD5 hc hMG hML i hi)
    · exact DerivationFormula.zero_mem_logDerivations
  · refine DerivationFormula.sum_mem_logDerivations _ _ fun l _ => ?_
    split_ifs with hl
    · exact DerivationFormula.smul_mem_logDerivations (hCl l hl) (ExpansionFormula.scaledParamDerivation_mem_chartLogDerivations_of_le hS hL1 hDer h7 hD5 hc hMG hML l hl)
    · exact DerivationFormula.zero_mem_logDerivations

theorem principalPart_up {X : Derivation k E E} (hfp : ∀ p, Statement.derivCoordCoeff S X p ∈ S.strictHenselization) (Bco : Fin S.dim → Fin S.dim → E)
    (θ : Derivation k (S.extendedTower.stageField S.frame S.extendedTower.numBlocks) (S.extendedTower.stageField S.frame S.extendedTower.numBlocks)) (hθ : θ ∈ c.logDerivations)
    (hθX : ∀ a ∈ algClosureInCompletion S.residueField, derivationToFun θ a = derivationToFun (Statement.residueDerivation S X) a) {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) :
    principalPart S X Bco Mv (S.residueEvalInv a) = S.residueEvalInv (derivationToFun θ a) := by
  obtain ⟨-, hD⟩ := derivationTauPart_mem_lam hS hL1 hDer h7 hD5 hc hMG hML hfp θ hθ hθX
  have hua : S.residueEvalInv a ∈ S.liftFieldAlgClosure := (ExpansionFormula.lift_mem_liftFieldAlgClosure_and_eval_lift hS hL1 ha).1
  have h0 : ∀ i, S.scaledParamDerivation Mv i (S.residueEvalInv a) = 0 := fun i => ExpansionFormula.scaledParamDerivation_eq_zero_of_mem_liftFieldAlgClosure hS hL1 hDer hMG i hua
  change (derivationTauPart S X Mv + _ + _) (S.residueEvalInv a) = _
  rw [Derivation.add_apply, Derivation.add_apply, CodimOne.CurvesInputs.apply_up_eq_up_derivationToFun_of_isLiftOfResidueMap hS h7 hc hL1 hD ha,
    Curves.LocalToGlobal.derivation_finsetSum_apply, Curves.LocalToGlobal.derivation_finsetSum_apply]
  have e1 : ∀ i ∈ (Finset.univ : Finset (Fin S.dim)),
      (if (i : ℕ) < S.numRoots then ((S.residueEvalInv (Statement.derivParamLogResidue S X i) - S.residueEvalInv (Statement.monomialLogDerivative S X (Mv i))) * S.scaledParam Mv i) • S.scaledParamDerivation Mv i
        else (0 : Derivation k E E)) (S.residueEvalInv a) = 0 := fun i _ => by
    split_ifs
    · rw [Derivation.smul_apply, h0, smul_zero]
    · rfl
  have e2 : ∀ l ∈ (Finset.univ : Finset (Fin S.dim)),
      (if S.numRoots ≤ (l : ℕ) then (S.liftedMonomial (-(Mv l)) * S.residueEvalInv (Statement.derivParamResidue S X l) +
          (∑ l' : Fin S.dim, if S.numRoots ≤ (l' : ℕ) then S.liftedMonomial (Mv l' - Mv l) * Bco l l' * S.scaledParam Mv l' else 0) -
          S.residueEvalInv (Statement.monomialLogDerivative S X (Mv l)) * S.scaledParam Mv l) • S.scaledParamDerivation Mv l
        else (0 : Derivation k E E)) (S.residueEvalInv a) = 0 := fun l _ => by
    split_ifs
    · rw [Derivation.smul_apply, h0, smul_zero]
    · rfl
  rw [Finset.sum_eq_zero e1, Finset.sum_eq_zero e2, add_zero, add_zero]

theorem principalPart_omega_of_le {X : Derivation k E E} (Bco : Fin S.dim → Fin S.dim → E) (L : Fin S.dim) (hL : S.numRoots ≤ (L : ℕ)) :
    principalPart S X Bco Mv (S.scaledParam Mv L) = S.liftedMonomial (-(Mv L)) * S.residueEvalInv (Statement.derivParamResidue S X L) +
        (∑ l' : Fin S.dim, if S.numRoots ≤ (l' : ℕ) then S.liftedMonomial (Mv l' - Mv L) * Bco L l' * S.scaledParam Mv l' else 0) -
        S.residueEvalInv (Statement.monomialLogDerivative S X (Mv L)) * S.scaledParam Mv L := by
  have hd : ∀ i j, S.scaledParamDerivation Mv i (S.scaledParam Mv j) = if i = j then 1 else 0 := fun i j =>
    (ExpansionFormula.scaledParamDerivation_actsViaResidueEval_zero_and_apply_omega hS hL1 hDer hMG i).2 j
  change (derivationTauPart S X Mv + _ + _) (S.scaledParam Mv L) = _
  rw [Derivation.add_apply, Derivation.add_apply, derivationTauPart_omega hS hL1 hDer X hMG, zero_add,
    Curves.LocalToGlobal.derivation_finsetSum_apply, Curves.LocalToGlobal.derivation_finsetSum_apply]
  have e1 : ∀ i ∈ (Finset.univ : Finset (Fin S.dim)),
      (if (i : ℕ) < S.numRoots then ((S.residueEvalInv (Statement.derivParamLogResidue S X i) - S.residueEvalInv (Statement.monomialLogDerivative S X (Mv i))) * S.scaledParam Mv i) • S.scaledParamDerivation Mv i
        else (0 : Derivation k E E)) (S.scaledParam Mv L) = 0 := fun i _ => by
    split_ifs with hi
    · have hne : i ≠ L := fun h => by rw [h] at hi; omega
      rw [Derivation.smul_apply, hd, if_neg hne, smul_zero]
    · rfl
  rw [Finset.sum_eq_zero e1, zero_add, Finset.sum_eq_single L]
  · rw [if_pos hL, Derivation.smul_apply, hd, if_pos rfl, smul_eq_mul, mul_one]
  · intro l _ hlL
    split_ifs
    · rw [Derivation.smul_apply, hd, if_neg hlL, smul_zero]
    · rfl
  · intro h; exact absurd (Finset.mem_univ L) h

end Hash

end Foliation.AllRanks.Local.TerminalCase
