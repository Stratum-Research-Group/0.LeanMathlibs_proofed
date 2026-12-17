import Foliation.AllRanks.Local.GradedData.GradedLogDerivationExpansion
import Foliation.AllRanks.Local.TerminalCase.HashMainPartLattice
import Foliation.AllRanks.Local.TerminalCase.HashExpansionGeneral
import Foliation.AllRanks.Local.LieAlgebroid.TangentCaseResidueDerivation

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

open Curves.Local.Derivations Curves.Local.BoundedCase Curves.LocalToGlobal StrictHenselianSetting GradedData RuleLists Foliation.Statement
open DerivationFormula

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

theorem derivCoordCoeff_smul (s : E) (X : Derivation k E E) (p : S.CoordIndex) : Statement.derivCoordCoeff S (s • X) p = s * Statement.derivCoordCoeff S X p := by
  rcases p with i | j | q
  · show (s • X) (S.monomialCoordLift i) / S.monomialCoordLift i = s * (X (S.monomialCoordLift i) / S.monomialCoordLift i)
    rw [Derivation.smul_apply, smul_eq_mul, mul_div_assoc]
  · show (s • X) (S.transcendentalCoordLift j) = s * X (S.transcendentalCoordLift j)
    rw [Derivation.smul_apply, smul_eq_mul]
  · show (s • X) (S.towerCoordLift q) = s * X (S.towerCoordLift q)
    rw [Derivation.smul_apply, smul_eq_mul]

theorem derivParamLogCoeff_smul (s : E) (X : Derivation k E E) (i : Fin S.dim) : Statement.derivParamLogCoeff S (s • X) i = s * Statement.derivParamLogCoeff S X i := by
  show (s • X) (S.regularParams i) / S.regularParams i = s * (X (S.regularParams i) / S.regularParams i)
  rw [Derivation.smul_apply, smul_eq_mul, mul_div_assoc]

theorem derivParam_smul (s : E) (X : Derivation k E E) (l : Fin S.dim) : Statement.derivParam S (s • X) l = s * Statement.derivParam S X l := by
  show (s • X) (S.regularParams l) = s * X (S.regularParams l)
  rw [Derivation.smul_apply, smul_eq_mul]

theorem derivParamLogCoeff_mem_osharp {X : Derivation k E E} (hX : IsLogDerivation S X) {i : Fin S.dim} (hi : (i : ℕ) < S.numRoots) :
    Statement.derivParamLogCoeff S X i ∈ S.kummerNormalization := by
  obtain ⟨g, hg, he⟩ := hX.2 i hi
  show X (S.regularParams i) / S.regularParams i ∈ S.kummerNormalization
  by_cases h0 : S.regularParams i = 0
  · rw [h0, div_zero]; exact S.kummerNormalization.zero_mem
  · rw [he, mul_div_cancel_left₀ _ h0]; exact hg

section Smul

variable (hS : S.IsStandardRings) {X : Derivation k E E} (hX : IsLogDerivation S X) {g : ℝ} (hg : g ∈ divisibleValueGroup S.residueField)
include hS hX hg

theorem residueEval_xpow_mul {h : E} (hh : h ∈ S.strictHenselization) : S.residueEval (S.liftedMonomial g * h) = S.frame.valuePow g * S.residueEval h := by
  have hL1 := GradedData.coefficientFieldLifts_of_toIsStandardRings hS
  rw [hS.residueEval_mul _ (TerminalCase.X_mem_Osh_setting S g) _ hh, (xpowLift_mem_and_ev hS hL1 hg).2]

theorem up_residueEval_xpow_mul {h : E} (hh : h ∈ S.strictHenselization) : S.residueEvalInv (S.residueEval (S.liftedMonomial g * h)) = S.liftedMonomial g * S.residueEvalInv (S.residueEval h) := by
  have hL1 := GradedData.coefficientFieldLifts_of_toIsStandardRings hS
  rw [residueEval_xpow_mul hS hX hg hh, GradedData.up_mul hS hL1 ((frame_isMonomialFrame hS).valuePow_mem _ hg) (ev_mem_Ka hS hh)]
  rfl

theorem hasCoefficientExpansions_smul (hT : ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → Statement.derivParamResidue S X l = 0) {fpc : S.CoordIndex → Fin S.dim → E}
    {aij : Fin S.dim → Fin S.dim → E} {Bco eli : Fin S.dim → Fin S.dim → E} {elll : Fin S.dim → Fin S.dim → Fin S.dim → E}
    (hE : HasCoefficientExpansions S X fpc aij Bco eli elll) :
    HasCoefficientExpansions S (S.liftedMonomial g • X) (fun p i => S.liftedMonomial g * fpc p i) (fun i j => S.liftedMonomial g * aij i j) (fun l l' => S.liftedMonomial g * Bco l l')
      (fun l i => S.liftedMonomial g * eli l i) (fun l l' l'' => S.liftedMonomial g * elll l l' l'') := by
  have hL1 := GradedData.coefficientFieldLifts_of_toIsStandardRings hS
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hE
  have hsO : S.liftedMonomial g ∈ S.strictHenselization := TerminalCase.X_mem_Osh_setting S g
  have hfpO : ∀ p, Statement.derivCoordCoeff S X p ∈ S.strictHenselization := fun p => hS.kummerNormalization_le (CodimOne.CurvesInputs.derivCoordCoeff_mem_Osharp hS hX.1 p)
  refine ⟨fun p => ?_, fun i hi => ?_, fun l hl => ?_, fun p i => S.strictHenselization.mul_mem hsO (h4 p i),
    fun i j => S.strictHenselization.mul_mem hsO (h5 i j), fun l i => S.strictHenselization.mul_mem hsO (h6 l i),
    fun l l' l'' => S.strictHenselization.mul_mem hsO (h7 l l' l''), fun l l' => GradedData.mul_mem_liftFieldAlgClosure hS hL1 (xpowLift_mem_and_ev hS hL1 hg).1 (h8 l l')⟩
  · rw [derivCoordCoeff_smul, up_residueEval_xpow_mul hS hX hg (hfpO p)]
    conv_lhs => rw [h1 p]
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  · have haO : Statement.derivParamLogCoeff S X i ∈ S.strictHenselization := hS.kummerNormalization_le (derivParamLogCoeff_mem_osharp hX hi)
    rw [show Statement.derivParamLogResidue S (S.liftedMonomial g • X) i = S.residueEval (Statement.derivParamLogCoeff S (S.liftedMonomial g • X) i) from rfl, derivParamLogCoeff_smul, up_residueEval_xpow_mul hS hX hg haO]
    conv_lhs => rw [h2 i hi]
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  · have heO : Statement.derivParam S X l ∈ S.strictHenselization := hS.kummerNormalization_le (hX.1 _ (hS.regularParams_mem l))
    have h0 : Statement.derivParamResidue S X l = 0 := hT l hl
    have hY0 : Statement.derivParamResidue S (S.liftedMonomial g • X) l = 0 := by
      unfold Statement.derivParamResidue; rw [derivParam_smul, residueEval_xpow_mul hS hX hg heO]; unfold Statement.derivParamResidue at h0; rw [h0, mul_zero]
    rw [hY0, derivParam_smul]
    conv_lhs => rw [h3 l hl]
    rw [h0, GradedData.up_zero hS hL1]
    simp only [zero_add, mul_add, Finset.mul_sum]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun l' _ => ?_
        split_ifs <;> ring
      · refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
    · refine Finset.sum_congr rfl fun l' _ => Finset.sum_congr rfl fun l'' _ => ?_
      split_ifs <;> ring

end Smul

section Der

variable (hS : S.IsStandardRings) {X : Derivation k E E} (hX : IsLogDerivation S X) {g : ℝ} (hg : g ∈ divisibleValueGroup S.residueField)
include hS hX hg

theorem residueDerivation_smul {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) :
    derivationToFun (Statement.residueDerivation S (S.liftedMonomial g • X)) a = S.frame.valuePow g * derivationToFun (Statement.residueDerivation S X) a := by
  have hL1 := GradedData.coefficientFieldLifts_of_toIsStandardRings hS
  have hDer := CodimOne.CurvesInputs.dualDerivationsExist_of_coefficientFieldLifts S hS hL1
  have hxK : S.frame.valuePow g ∈ algClosureInCompletion S.residueField := (frame_isMonomialFrame hS).valuePow_mem _ hg
  have htk : ((toAlgClosureInCompletion S.residueField (S.frame.valuePow g) : algClosureInCompletion S.residueField) : Ω) = S.frame.valuePow g := by
    unfold toAlgClosureInCompletion; rw [dif_pos hxK]
  have hsm : ∀ b ∈ algClosureInCompletion S.residueField, derivationToFun (toAlgClosureInCompletion S.residueField (S.frame.valuePow g) • Statement.residueDerivation S X) b = S.frame.valuePow g * derivationToFun (Statement.residueDerivation S X) b := by
    intro b hb
    rw [CoordinateDerivation.derivationToFun_eq_apply _ hb, CoordinateDerivation.derivationToFun_eq_apply _ hb, Derivation.smul_apply, smul_eq_mul,
      MulMemClass.coe_mul, htk]
  have hfpO : ∀ p, Statement.derivCoordCoeff S X p ∈ S.strictHenselization := fun p => hS.kummerNormalization_le (CodimOne.CurvesInputs.derivCoordCoeff_mem_Osharp hS hX.1 p)
  have hsO : S.liftedMonomial g ∈ S.strictHenselization := TerminalCase.X_mem_Osh_setting S g
  have e := TerminalCase.residueDerivation_eq_of_coord hS hL1 hDer (X := S.liftedMonomial g • X) (toAlgClosureInCompletion S.residueField (S.frame.valuePow g) • Statement.residueDerivation S X)
    (fun p => by
      rw [hsm _ (CodimOne.CurvesInputs.residueCoord_mem_Ka hS p),
        CodimOne.CurvesInputs.derivationToFun_residueDerivation_residueCoord hS hX.1 (isCoordDerivation_coordDerivation_of_toIsStandardRings hS) p, derivCoordCoeff_smul,
        residueEval_xpow_mul hS hX hg (hfpO p)]
      unfold frameSelfFactor; ring)
    (fun p => by rw [derivCoordCoeff_smul]; exact S.strictHenselization.mul_mem hsO (hfpO p))
  rw [e]; exact hsm a ha

end Der

theorem logDeriv_xpow_mem_chart (hS : S.IsStandardRings) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {θ : Derivation k (S.extendedTower.stageField S.frame S.extendedTower.numBlocks) (S.extendedTower.stageField S.frame S.extendedTower.numBlocks)} (hθ : θ ∈ c.logDerivations) {m : ℝ} (hmL : m ∈ c.lattice)
    (hmG : m ∈ divisibleValueGroup S.residueField) (hm0 : S.frame.valuePow |m| ∈ c.stageRing 0) :
    derivationToFun θ (S.frame.valuePow m) / S.frame.valuePow m ∈ c.stageRing S.extendedTower.numBlocks := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h14,
    -, -, -, -, -, -, -, -, -, -⟩ := allStatements_of_std S.residueField S.frame hS.frame_standard
  have hF := frame_isMonomialFrame hS
  have htop : S.extendedTower.stageField S.frame S.extendedTower.numBlocks = algClosureInCompletion S.residueField := hS.extendedTower_spec.2.2.2.2.2.2
  have hT : S.extendedTower.IsBlockTower S.frame := hS.extendedTower_spec.2.2.2.2.2.1
  have hxL : S.frame.valuePow m ∈ S.extendedTower.stageField S.frame S.extendedTower.numBlocks := by rw [htop]; exact hF.valuePow_mem _ hmG
  have hne : S.frame.valuePow m ≠ 0 := hF.valuePow_ne_zero _ hmG
  have h1 : S.frame.valuePow (-m) * S.frame.valuePow m = 1 := by
    rw [← hF.valuePow_add _ (neg_mem hmG) _ hmG, neg_add_cancel, Curves.Local.Derivations.xpow_zero hF]
  have hMU : c.IsMonomialTimesUnit S.extendedTower.numBlocks (addValReal ((⟨S.frame.valuePow m, hxL⟩ : S.extendedTower.stageField S.frame S.extendedTower.numBlocks) : Ω))
      (⟨S.frame.valuePow m, hxL⟩ : S.extendedTower.stageField S.frame S.extendedTower.numBlocks) := by
    show c.IsMonomialTimesUnit S.extendedTower.numBlocks (addValReal (S.frame.valuePow m)) (S.frame.valuePow m)
    rw [hF.addValReal_valuePow _ hmG]
    refine ⟨hne, hmL, ?_, ?_, hm0⟩
    · rw [h1]; exact (c.stageRing _).one_mem
    · rw [mul_inv_cancel₀ hne]; exact (c.stageRing _).one_mem
  obtain ⟨g, hg, hgeq⟩ := h14.1 S.extendedTower hT c hc ⟨S.frame.valuePow m, hxL⟩ (fun h => hne (congrArg Subtype.val h)) hMU θ hθ
  rw [derivationToFun_apply_of_mem θ hxL, hgeq, mul_div_cancel_left₀ _ hne]
  exact hg

end Foliation.AllRanks.Local.LieAlgebroid
