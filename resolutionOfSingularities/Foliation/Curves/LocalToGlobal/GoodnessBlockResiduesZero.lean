import Foliation.Curves.LocalToGlobal.GoodnessBlockResidueNonzero

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase LocalToGlobal

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

variable {S : StrictHenselianSetting k Ω E}

theorem maxFrameCoeff_ne_zero {K : IntermediateField k Ω} (F : MonomialFrame K) (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) : maxFrameCoeff F D ≠ 0 := by
  classical
  unfold maxFrameCoeff
  split_ifs with h
  · have hne : Nonempty (Fin F.valueRank ⊕ Fin F.residueTrdeg) := ⟨h.choose⟩
    have hmax := (Finite.exists_max (fun e => ‖frameCoeffs F D e‖)).choose_spec
    intro h0
    have := hmax h.choose
    unfold maxFrameCoeffIndex at h0
    rw [h0, norm_zero] at this
    exact h.choose_spec (norm_le_zero_iff.1 this)
  · exact one_ne_zero

namespace GoodnessData

variable {Ch : ExpansionChoices S} {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {s0 M γT : ℝ}
variable (H : GoodnessData S Ch Cq c s0 M γT)
include H

theorem chartMonomialCoord_mem_Pw (i : Fin S.frame.valueRank) : S.chartMonomialCoord c i ∈ S.positiveValuationSet := by
  have hg := H.isChart.isBaseChart.exponent_mem i
  show ‖S.residueEval (S.liftedMonomial (c.exponent i))‖ < 1
  rw [ev_X H.isStd H.b2L1 hg]; exact norm_xpow_lt_one H.isStd hg (H.isChart.isBaseChart.exponent_pos i)

theorem isGoodDerivation_add_sum_X_smul_iff {V : Derivation k E E} (hV : V ∈ S.chartLogDerivations c (S.scaleExponent s0 M)) {n : ℕ} (N : Fin n → ℝ)
    (W : Fin n → Derivation k E E) (hW : ∀ i, W i ∈ S.chartLogDerivations c (S.scaleExponent s0 M))
    (hN : ∀ i, N i ∈ c.lattice ∧ S.frame.valuePow (N i) ∈ c.stageRing 0 ∧ 0 < N i) :
    S.IsGoodDerivation (S.chartScaledHenselization c (S.scaleExponent s0 M)) V ↔ S.IsGoodDerivation (S.chartScaledHenselization c (S.scaleExponent s0 M)) (V + ∑ i, S.liftedMonomial (N i) • W i) :=
  isGoodDerivation_iff_isGoodDerivation_add_sum_smul H.isHenselianLocalAt_R_Mv (S.chartMonomialCoord c) (fun i => ⟨chartMonomialCoord_mem_R H.isStd H.c1L7 H.isChart H.b2L1 i _, H.chartMonomialCoord_mem_Pw i⟩) (S.chartBoundary c (S.scaleExponent s0 M))
    (fun _ ⟨i, hi⟩ => Or.inl ⟨i, hi⟩) hV W hW (fun i => S.liftedMonomial (N i)) fun i =>
      exists_X_eq_sum_chartMonomialCoord_mul_of_mem_Lat H.isStd H.c1L7 H.isChart H.b2L1 H.c1L5 H.c1D5mon (hN i).1 (hN i).2.1 (hN i).2.2 _

theorem El_eq_zero_of_noNonzeroParamResidue (hB : S.NoNonzeroParamResidue) {l : Fin S.dim} (hl : S.numRoots ≤ (l : ℕ)) : S.derivParamResidue l = 0 := by
  by_contra h; exact hB ⟨l, hl, h⟩

theorem omegaConstantPart_eq_zero_of_noNonzeroParamResidue (hB : S.NoNonzeroParamResidue) (t : E) : omegaConstantPart S s0 M t = 0 := by
  unfold omegaConstantPart
  refine Finset.sum_eq_zero fun l _ => ?_
  split_ifs with hl
  · rw [H.El_eq_zero_of_noNonzeroParamResidue hB hl, up_zero H.b2L1 H.isStd, mul_zero, zero_smul]
  · rfl

theorem X_neg_smul_normalizedDerivation_decomposition_of_noNonzeroParamResidue (hB : S.NoNonzeroParamResidue) : ∃ W0 ∈ S.chartLogDerivations c (S.scaleExponent s0 M),
    S.liftedMonomial (-s0) • S.normalizedDerivation = S.liftedMonomial (-s0) • residueDerivationLift S s0 M + omegaLinearPart S Ch s0 M (S.liftedMonomial (-s0)) -
      rescalingCorrectionPart S s0 M (S.liftedMonomial (-s0)) + S.liftedMonomial (M - S.errorExponent Ch.scaleConstant (S.centreBound Cq c.dataPairs) s0 - s0) • W0 := by
  obtain ⟨W0, hW0, hδ⟩ := H.normalizedDerivation_eq_normalizedDerivationPrincipalPart_add_X_smul_chartLogDerivations
  refine ⟨W0, hW0, ?_⟩
  have hr : S.liftedMonomial (-s0) * S.liftedMonomial (M - S.errorExponent Ch.scaleConstant (S.centreBound Cq c.dataPairs) s0) = S.liftedMonomial (M - S.errorExponent Ch.scaleConstant (S.centreBound Cq c.dataPairs) s0 - s0) := by
    rw [← X_add H.isStd H.b2L1 ((divisibleValueGroup S.residueField).neg_mem H.s0_mem_divisibleValueGroup) ((divisibleValueGroup S.residueField).sub_mem H.M_mem_divisibleValueGroup H.errorExponent_mem_divisibleValueGroup)]; congr 1; ring
  rw [hδ, smul_add, smul_smul, hr, smul_normalizedDerivationPrincipalPart_decomposition, H.omegaConstantPart_eq_zero_of_noNonzeroParamResidue hB, add_zero]

theorem remainder_exponent_admissible_of_noNonzeroParamResidue (hB : S.NoNonzeroParamResidue) :
    M - S.errorExponent Ch.scaleConstant (S.centreBound Cq c.dataPairs) s0 - s0 ∈ c.lattice ∧
      S.frame.valuePow (M - S.errorExponent Ch.scaleConstant (S.centreBound Cq c.dataPairs) s0 - s0) ∈ c.stageRing 0 ∧ 0 < M - S.errorExponent Ch.scaleConstant (S.centreBound Cq c.dataPairs) s0 - s0 :=
  ⟨c.lattice.sub_mem (c.lattice.sub_mem H.M_mem_Lat H.errorExponent_mem_Lat) H.s0_mem_Lat, H.xpow_M_sub_errorExponent_sub_s0_mem_R_zero hB,
    by have := H.choiceM.2.2.2.2.2.2.2.2.2 hB; linarith⟩

theorem gam_eq_s0_of_noNonzeroParamResidue (hB : S.NoNonzeroParamResidue) : S.goodnessExponent s0 M = s0 := by unfold StrictHenselianSetting.goodnessExponent; rw [if_neg hB]

theorem isGoodChartLogDerivation_X_neg_gam_smul_normalizedDerivation_of_paramResiduesZeroAndResidueDerivationZero (hB0 : S.ParamResiduesZeroAndResidueDerivationZero) : S.IsGoodChartLogDerivation c (S.scaleExponent s0 M) (S.liftedMonomial (-(S.goodnessExponent s0 M)) • S.normalizedDerivation) := by
  have hB : S.NoNonzeroParamResidue := hB0.1
  rw [H.gam_eq_s0_of_noNonzeroParamResidue hB]
  obtain ⟨W0, hW0, hV⟩ := H.X_neg_smul_normalizedDerivation_decomposition_of_noNonzeroParamResidue hB
  have hs : (s0 : EReal) = S.minSlope := H.choiceM.2.2.2.1 hB0

  have htau : ∀ h ∈ S.chartScaledHenselization c (S.scaleExponent s0 M), residueDerivationLift S s0 M h = 0 := by
    refine H.derivation_eq_zero_on_R_of_generators _ (fun h hh => ?_) (H.residueDerivationLift_apply_omega)
    have hl := H.residueDerivationLift_isLiftOfResidueMap h hh.1
    refine eq_of_ev_eq_of_mem_liftFieldAlgClosure' H.b2L1 hl.1 (zero_mem_liftFieldAlgClosure' H.b2L1) ?_
    rw [hl.2, hB0.2, derivationToFun_zero, ev_zero H.isStd]
  have hell : rescalingCorrectionPart S s0 M (S.liftedMonomial (-s0)) = 0 := by
    have h0 : ∀ N, S.monomialLogDerivative N = 0 := fun N => by unfold StrictHenselianSetting.monomialLogDerivative; rw [hB0.2, derivationToFun_zero, zero_div]
    unfold rescalingCorrectionPart
    simp only [h0, up_zero H.b2L1 H.isStd, mul_zero, zero_mul, zero_smul, ite_self, Finset.sum_const_zero, add_zero]
  set V := omegaLinearPart S Ch s0 M (S.liftedMonomial (-s0)) + ∑ i : Fin 1, S.liftedMonomial ((fun _ => M - S.errorExponent Ch.scaleConstant (S.centreBound Cq c.dataPairs) s0 - s0) i) •
    (fun _ => W0) i with hVdef
  have hagree : ∀ h ∈ S.chartScaledHenselization c (S.scaleExponent s0 M), (S.liftedMonomial (-s0) • S.normalizedDerivation) h = V h := by
    intro h hh
    rw [hV, hell, hVdef, Fin.sum_univ_one]
    simp only [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul, htau h hh, mul_zero, zero_add, sub_zero]
  rw [isGoodChartLogDerivation_congr H.chartBoundary_subset_R hagree]
  have hXR : S.liftedMonomial (M - S.errorExponent Ch.scaleConstant (S.centreBound Cq c.dataPairs) s0 - s0) ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) := H.X_mem_R_Mv (H.remainder_exponent_admissible_of_noNonzeroParamResidue hB).2.1
  refine ⟨?_, (H.isGoodDerivation_add_sum_X_smul_iff (H.V0_mem_chartLogDerivations hB) _ _ (fun _ => hW0) fun _ => H.remainder_exponent_admissible_of_noNonzeroParamResidue hB).1 (H.V0_isGoodDerivation_of_eq_minSlope hB hs)⟩
  rw [hVdef, Fin.sum_univ_one]
  exact add_mem_logDerivations' (H.V0_mem_chartLogDerivations hB) (smul_mem_logDerivations' hW0 hXR)

end GoodnessData

end Foliation.Curves.LocalToGlobal
