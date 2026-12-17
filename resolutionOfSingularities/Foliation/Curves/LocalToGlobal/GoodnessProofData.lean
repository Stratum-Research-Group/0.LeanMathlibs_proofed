import Foliation.Curves.LocalToGlobal.LogarithmicDerivativesOnCharts

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase LocalToGlobal

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

structure GoodnessData (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S) (Cq : Ω → ℝ) (c : TowerChart S.frame S.extendedTower) (s0 M γT : ℝ) : Prop where
  isStd : S.IsStandard
  isOK : Ch.IsValid
  b2L1 : CoefficientFieldLifts S
  b2L2 : ValuationRingPreimageHenselian S
  b2L4 : ScaledHenselizationPassesDown S
  b2L5 : TowerDerivationsBoundedOnCharts S
  b2D5 : ChartScaledHenselizationIsRegular S
  b2D6 : ResidueDerivationExtension S Ch
  b2P1 : PrincipalPartApproximation S Ch
  b2D6Der : DualDerivationsExist S
  c1L5 : BlockRingHenselisationOverHenselianBase S.residueField S.frame
  c1L7 : ChartRingsRegularHenselisation S.residueField S.frame
  c1L12 : ChartGoodPerturbationInvariance S.residueField S.frame
  c1D5mon : BaseMonomialMembership S.residueField S.frame
  cqOK : S.IsCentreBoundAdmissible Cq
  choiceM : S.IsScaleChoice Ch Cq c s0 M γT
  meetsB : S.ChartMeetsRequirements Ch Cq c s0 M γT

namespace GoodnessData

variable {S : StrictHenselianSetting k Ω E} {Ch : ExpansionChoices S} {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {s0 M γT : ℝ}
variable (H : GoodnessData S Ch Cq c s0 M γT)
include H

theorem isChart : c.IsTowerChart := H.meetsB.1
theorem s0_mem_divisibleValueGroup : s0 ∈ divisibleValueGroup S.residueField := H.choiceM.1
theorem M_mem_divisibleValueGroup : M ∈ divisibleValueGroup S.residueField := H.choiceM.2.1
theorem constants_mem_Lat : Ch.scaleConstant ∈ c.lattice ∧ S.centreBound Cq c.dataPairs ∈ c.lattice ∧ Ch.minScale ∈ c.lattice ∧ M ∈ c.lattice ∧ s0 ∈ c.lattice ∧
    (S.ParamResiduesZeroAndResidueDerivationNeZero → γT ∈ c.lattice) ∧ (1 : ℝ) ∈ c.lattice := H.meetsB.2.2.2.2.2.2.1
theorem xpow_mem_R_zero_of_mem_baseChartExponents {N : ℝ} (hN : N ∈ S.baseChartExponents Ch Cq c s0 M γT) : S.frame.valuePow N ∈ c.stageRing 0 := H.meetsB.2.2.2.2.2.2.2 N hN
theorem monoUnit_of_mem_monomialUnitList {h : Ω} (hh : h ∈ S.monomialUnitList Ch) (h0 : h ≠ 0) : c.IsMonomialTimesUnit S.extendedTower.numBlocks (addValReal h) h := H.meetsB.2.2.1 h hh h0

theorem C_mem_Lat : Ch.scaleConstant ∈ c.lattice := H.constants_mem_Lat.1
theorem CT_mem_Lat : S.centreBound Cq c.dataPairs ∈ c.lattice := H.constants_mem_Lat.2.1
theorem M_mem_Lat : M ∈ c.lattice := H.constants_mem_Lat.2.2.2.1
theorem s0_mem_Lat : s0 ∈ c.lattice := H.constants_mem_Lat.2.2.2.2.1
theorem C_mem_divisibleValueGroup : Ch.scaleConstant ∈ divisibleValueGroup S.residueField := mem_divisibleValueGroup_of_mem_Lat H.isChart H.C_mem_Lat
theorem CT_mem_divisibleValueGroup : S.centreBound Cq c.dataPairs ∈ divisibleValueGroup S.residueField := mem_divisibleValueGroup_of_mem_Lat H.isChart H.CT_mem_Lat
theorem minScale_mem_divisibleValueGroup : Ch.minScale ∈ divisibleValueGroup S.residueField := H.isOK.minScale_spec.1

theorem Mv_mem_divisibleValueGroup_and_Lat (i : Fin S.dim) : S.scaleExponent s0 M i ∈ divisibleValueGroup S.residueField ∧ S.scaleExponent s0 M i ∈ c.lattice :=
  ⟨Mv_mem_divisibleValueGroup H.s0_mem_divisibleValueGroup H.M_mem_divisibleValueGroup i, Mv_mem_addSubgroup H.s0_mem_Lat H.M_mem_Lat i⟩

theorem errorExponent_mem_divisibleValueGroup : S.errorExponent Ch.scaleConstant (S.centreBound Cq c.dataPairs) s0 ∈ divisibleValueGroup S.residueField := by
  unfold StrictHenselianSetting.errorExponent
  exact (divisibleValueGroup S.residueField).add_mem ((divisibleValueGroup S.residueField).add_mem H.C_mem_divisibleValueGroup H.CT_mem_divisibleValueGroup)
    (by have := natCast_mul_mem_divisibleValueGroup' (abs_mem_divisibleValueGroup H.s0_mem_divisibleValueGroup) (2 * S.dim); push_cast at this; simpa [mul_assoc] using this)

theorem errorExponent_mem_Lat : S.errorExponent Ch.scaleConstant (S.centreBound Cq c.dataPairs) s0 ∈ c.lattice := by
  unfold StrictHenselianSetting.errorExponent
  exact c.lattice.add_mem (c.lattice.add_mem H.C_mem_Lat H.CT_mem_Lat)
    (by have := natCast_mul_mem_addSubgroup (abs_mem_addSubgroup H.s0_mem_Lat) (2 * S.dim); push_cast at this; simpa [mul_assoc] using this)

theorem R_Mv_le_Osh : S.chartScaledHenselization c (S.scaleExponent s0 M) ≤ S.strictHenselization := R_le_Osh H.b2L2 H.b2D5 H.isChart H.Mv_mem_divisibleValueGroup_and_Lat
theorem isHenselianLocalAt_R_Mv : IsHenselianLocalAt (S.chartScaledHenselization c (S.scaleExponent s0 M)) S.positiveValuationSet := isHenselianLocalAt_R H.b2L2 H.b2D5 H.isChart H.Mv_mem_divisibleValueGroup_and_Lat

theorem xpow_C_mem_R_zero : S.frame.valuePow Ch.scaleConstant ∈ c.stageRing 0 := H.xpow_mem_R_zero_of_mem_baseChartExponents (by unfold StrictHenselianSetting.baseChartExponents; simp)
theorem xpow_CT_mem_R_zero : S.frame.valuePow (S.centreBound Cq c.dataPairs) ∈ c.stageRing 0 := H.xpow_mem_R_zero_of_mem_baseChartExponents (by unfold StrictHenselianSetting.baseChartExponents; simp)
theorem xpow_abs_s0_mem_R_zero : S.frame.valuePow |s0| ∈ c.stageRing 0 := H.xpow_mem_R_zero_of_mem_baseChartExponents (by unfold StrictHenselianSetting.baseChartExponents; simp)
theorem xpow_M_mem_R_zero : S.frame.valuePow M ∈ c.stageRing 0 := H.xpow_mem_R_zero_of_mem_baseChartExponents (by unfold StrictHenselianSetting.baseChartExponents; simp)
theorem xpow_Mv_sub_minScale_mem_R_zero (i : Fin S.dim) : S.frame.valuePow (S.scaleExponent s0 M i - Ch.minScale) ∈ c.stageRing 0 :=
  H.xpow_mem_R_zero_of_mem_baseChartExponents (by unfold StrictHenselianSetting.baseChartExponents; simp only [Set.mem_union, Set.mem_ofPred_eq]; exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))))
theorem xpow_CT_sub_rho_sub_Cq_mem_R_zero (p : S.extendedTower.Index) : S.frame.valuePow (S.centreBound Cq c.dataPairs - c.radius p - Cq (c.center p)) ∈ c.stageRing 0 :=
  H.xpow_mem_R_zero_of_mem_baseChartExponents (by unfold StrictHenselianSetting.baseChartExponents; simp only [Set.mem_union, Set.mem_ofPred_eq]
                                                  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨p, Or.inr rfl⟩)))))
theorem xpow_addValReal_El_sub_minParamResidueValuation_mem_R_zero (hA : S.ExistsNonzeroParamResidue) {l : Fin S.dim} (hl : S.numRoots ≤ (l : ℕ)) (h0 : S.derivParamResidue l ≠ 0) :
    S.frame.valuePow (addValReal (S.derivParamResidue l) - S.minParamResidueValuation.toReal) ∈ c.stageRing 0 :=
  H.xpow_mem_R_zero_of_mem_baseChartExponents (by unfold StrictHenselianSetting.baseChartExponents; simp only [Set.mem_union, Set.mem_ofPred_eq]
                                                  exact Or.inl (Or.inl (Or.inr ⟨hA, Or.inl ⟨l, hl, h0, rfl⟩⟩)))
theorem xpow_M_sub_minParamResidueValuation_sub_C_sub_CT_mem_R_zero (hA : S.ExistsNonzeroParamResidue) : S.frame.valuePow (M - S.minParamResidueValuation.toReal - Ch.scaleConstant - S.centreBound Cq c.dataPairs) ∈ c.stageRing 0 :=
  H.xpow_mem_R_zero_of_mem_baseChartExponents (by unfold StrictHenselianSetting.baseChartExponents; simp only [Set.mem_union, Set.mem_ofPred_eq]
                                                  exact Or.inl (Or.inl (Or.inr ⟨hA, Or.inr trivial⟩)))
theorem xpow_addValReal_derivParamLogResidue_sub_s0_mem_R_zero (hB : S.NoNonzeroParamResidue) {i : Fin S.dim} (hi : (i : ℕ) < S.numRoots) (h0 : S.derivParamLogResidue i ≠ 0) :
    S.frame.valuePow (addValReal (S.derivParamLogResidue i) - s0) ∈ c.stageRing 0 :=
  H.xpow_mem_R_zero_of_mem_baseChartExponents (by unfold StrictHenselianSetting.baseChartExponents; simp only [Set.mem_union, Set.mem_ofPred_eq]
                                                  exact Or.inl (Or.inr ⟨hB, Or.inl ⟨i, hi, h0, rfl⟩⟩))
theorem xpow_addValReal_alpha_sub_mul_s0_mem_R_zero (hB : S.NoNonzeroParamResidue) {l : Fin S.dim} (hl : S.numRoots ≤ (l : ℕ)) (h0 : S.connectionCoeff l ≠ 0) :
    S.frame.valuePow (addValReal (S.connectionCoeff l) - ((S.blockLength l : ℝ) - S.blockPosition l) * s0) ∈ c.stageRing 0 :=
  H.xpow_mem_R_zero_of_mem_baseChartExponents (by unfold StrictHenselianSetting.baseChartExponents; simp only [Set.mem_union, Set.mem_ofPred_eq]
                                                  exact Or.inl (Or.inr ⟨hB, Or.inr (Or.inl ⟨l, hl, h0, rfl⟩)⟩))
theorem xpow_M_sub_errorExponent_sub_s0_mem_R_zero (hB : S.NoNonzeroParamResidue) : S.frame.valuePow (M - S.errorExponent Ch.scaleConstant (S.centreBound Cq c.dataPairs) s0 - s0) ∈ c.stageRing 0 :=
  H.xpow_mem_R_zero_of_mem_baseChartExponents (by unfold StrictHenselianSetting.baseChartExponents; simp only [Set.mem_union, Set.mem_ofPred_eq]
                                                  exact Or.inl (Or.inr ⟨hB, Or.inr (Or.inr (Or.inl trivial))⟩))
theorem xpow_gammaT_sub_minSlope_mem_R_zero (hB : S.NoNonzeroParamResidue) (hB1 : S.ParamResiduesZeroAndResidueDerivationNeZero) (hlt : S.minSlope < (γT : EReal)) :
    S.frame.valuePow (γT - S.minSlope.toReal) ∈ c.stageRing 0 :=
  H.xpow_mem_R_zero_of_mem_baseChartExponents (by unfold StrictHenselianSetting.baseChartExponents; simp only [Set.mem_union, Set.mem_ofPred_eq]
                                                  exact Or.inl (Or.inr ⟨hB, Or.inr (Or.inr (Or.inr ⟨hB1, hlt, trivial⟩))⟩))

end GoodnessData

end Foliation.Curves.LocalToGlobal
