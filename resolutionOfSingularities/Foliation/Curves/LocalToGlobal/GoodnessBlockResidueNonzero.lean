import Foliation.Curves.LocalToGlobal.DeltaZeroDecomposition

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase LocalToGlobal

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

variable {S : StrictHenselianSetting k Ω E}

namespace GoodnessData

variable {Ch : ExpansionChoices S} {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {s0 M γT : ℝ}
variable (H : GoodnessData S Ch Cq c s0 M γT)
include H

theorem X_CT_smul_coordDerivationScaled_mem_chartLogDerivations (p : S.CoordIndex) : S.liftedMonomial (S.centreBound Cq c.dataPairs) • S.coordDerivationScaled (S.scaleExponent s0 M) p ∈ S.chartLogDerivations c (S.scaleExponent s0 M) := by
  obtain ⟨θ, hθ, hθe⟩ := H.exists_mem_Lam_eq_xpow_CT_mul_coordDerivation p
  refine H.mem_chartLogDerivations_of_isLiftOfResidueMap (θ := θ) (fun h hh => ?_) hθ fun j => ?_
  · have hXF := X_mem_liftFieldAlgClosure H.isStd H.b2L1 H.CT_mem_divisibleValueGroup
    have hT := (H.coordDerivationScaled_Mv_spec p).1 h hh
    refine ⟨by rw [Derivation.smul_apply, smul_eq_mul]; exact mul_mem_liftFieldAlgClosure' H.b2L1 hXF hT.1, ?_⟩
    have hL : S.residueEval h ∈ S.extendedTower.stageField S.frame S.extendedTower.numBlocks := mem_L_J_of_mem_Ka H.isStd H.c1L7 H.isChart H.b2L1 (ev_mem_Ka_of_mem_liftFieldAlgClosure H.b2L1 H.isStd hh)
    rw [Derivation.smul_apply, smul_eq_mul, H.isStd.residueEval_mul _ hXF.1 _ hT.1.1, ev_X H.isStd H.b2L1 H.CT_mem_divisibleValueGroup, hT.2,
      derivationToFun_eq_of_mem θ hL, hθe]
  · rw [Derivation.smul_apply, (H.coordDerivationScaled_Mv_spec p).2 j, smul_zero]

theorem ell_mem_Ka {N : ℝ} (hN : N ∈ divisibleValueGroup S.residueField) : S.monomialLogDerivative N ∈ algClosureInCompletion S.residueField := by
  unfold StrictHenselianSetting.monomialLogDerivative
  exact (algClosureInCompletion S.residueField).div_mem (derivationToFun_mem _ _) (xpow_mem_Ka H.isStd hN)

theorem X_mem_Pw_of_pos {N : ℝ} (hN : N ∈ divisibleValueGroup S.residueField) (h0 : 0 < N) : S.liftedMonomial N ∈ S.positiveValuationSet := by
  show ‖S.residueEval (S.liftedMonomial N)‖ < 1
  rw [ev_X H.isStd H.b2L1 hN]; exact norm_xpow_lt_one H.isStd hN h0

theorem isGoodChartLogDerivation_X_neg_gam_smul_normalizedDerivation_of_existsNonzeroParamResidue (hA : S.ExistsNonzeroParamResidue) : S.IsGoodChartLogDerivation c (S.scaleExponent s0 M) (S.liftedMonomial (-(S.goodnessExponent s0 M)) • S.normalizedDerivation) := by
  classical
  obtain ⟨l0, hl0, hE0, heA, -⟩ := minParamResidueValuation_attained hA
  have hs : s0 = 0 := H.choiceM.2.2.1 hA
  have heR : S.minParamResidueValuation.toReal = addValReal (S.derivParamResidue l0) := by rw [heA, nu_eq_coe_addValReal hE0]; rfl
  set e := S.minParamResidueValuation.toReal with he_def
  have heG : e ∈ divisibleValueGroup S.residueField := by rw [heR]; exact addValReal_mem_divisibleValueGroup' (El_mem_residueField H.isStd l0) hE0
  have hgam : S.goodnessExponent s0 M = e - M := by unfold StrictHenselianSetting.goodnessExponent; rw [if_pos hA]
  have hMv : ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → S.scaleExponent s0 M l = M := fun l hl => by
    unfold StrictHenselianSetting.scaleExponent; rw [if_neg (by omega), hs, mul_zero, add_zero]
  have hC2 : S.errorExponent Ch.scaleConstant (S.centreBound Cq c.dataPairs) s0 = Ch.scaleConstant + S.centreBound Cq c.dataPairs := by
    unfold StrictHenselianSetting.errorExponent; rw [hs, abs_zero, mul_zero, add_zero]

  have hCG := H.C_mem_divisibleValueGroup
  have hTG := H.CT_mem_divisibleValueGroup
  have hMG := H.M_mem_divisibleValueGroup
  have hK1G : M - e - Ch.scaleConstant - S.centreBound Cq c.dataPairs ∈ divisibleValueGroup S.residueField :=
    (divisibleValueGroup S.residueField).sub_mem ((divisibleValueGroup S.residueField).sub_mem ((divisibleValueGroup S.residueField).sub_mem hMG heG) hCG) hTG
  have hK1 : S.liftedMonomial (M - e - Ch.scaleConstant - S.centreBound Cq c.dataPairs) ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) := H.X_mem_R_Mv (H.xpow_M_sub_minParamResidueValuation_sub_C_sub_CT_mem_R_zero hA)
  have hXC : S.liftedMonomial Ch.scaleConstant ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) := H.X_mem_R_Mv H.xpow_C_mem_R_zero
  have hXT : S.liftedMonomial (S.centreBound Cq c.dataPairs) ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) := H.X_mem_R_Mv H.xpow_CT_mem_R_zero
  have hXM : S.liftedMonomial M ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) := H.X_mem_R_Mv H.xpow_M_mem_R_zero
  have ht : S.liftedMonomial (M - e) = S.liftedMonomial (M - e - Ch.scaleConstant - S.centreBound Cq c.dataPairs) * S.liftedMonomial (S.centreBound Cq c.dataPairs) * S.liftedMonomial Ch.scaleConstant := by
    rw [← X_add H.isStd H.b2L1 hK1G hTG, ← X_add H.isStd H.b2L1 ((divisibleValueGroup S.residueField).add_mem hK1G hTG) hCG]; congr 1; ring
  have hgam' : S.liftedMonomial (-(S.goodnessExponent s0 M)) = S.liftedMonomial (M - e) := by rw [hgam, neg_sub]
  set t := S.liftedMonomial (M - e) with ht_def

  obtain ⟨W0, hW0, hδ⟩ := H.normalizedDerivation_eq_normalizedDerivationPrincipalPart_add_X_smul_chartLogDerivations
  have hrem : t * S.liftedMonomial (M - S.errorExponent Ch.scaleConstant (S.centreBound Cq c.dataPairs) s0) =
      S.liftedMonomial (M - e - Ch.scaleConstant - S.centreBound Cq c.dataPairs) * S.liftedMonomial M := by
    rw [ht_def, ← X_add H.isStd H.b2L1 ((divisibleValueGroup S.residueField).sub_mem hMG heG) ((divisibleValueGroup S.residueField).sub_mem hMG H.errorExponent_mem_divisibleValueGroup),
      ← X_add H.isStd H.b2L1 hK1G hMG, hC2]; congr 1; ring
  have hV : S.liftedMonomial (-(S.goodnessExponent s0 M)) • S.normalizedDerivation = t • residueDerivationLift S s0 M + omegaLinearPart S Ch s0 M t + omegaConstantPart S s0 M t -
      rescalingCorrectionPart S s0 M t + (S.liftedMonomial (M - e - Ch.scaleConstant - S.centreBound Cq c.dataPairs) * S.liftedMonomial M) • W0 := by
    rw [hgam', hδ, smul_add, smul_smul, hrem, smul_normalizedDerivationPrincipalPart_decomposition]

  have hLtau : t • residueDerivationLift S s0 M ∈ S.chartLogDerivations c (S.scaleExponent s0 M) := by
    unfold residueDerivationLift
    rw [Finset.smul_sum]
    refine sum_mem_logDerivations' _ _ fun p _ => ?_
    have e1 : t • S.residueEvalInv (S.residueEval (S.derivCoordCoeff p)) • S.coordDerivationScaled (S.scaleExponent s0 M) p =
        (S.liftedMonomial (M - e - Ch.scaleConstant - S.centreBound Cq c.dataPairs) * (S.liftedMonomial Ch.scaleConstant * S.residueEvalInv (S.residueEval (S.derivCoordCoeff p)))) •
          (S.liftedMonomial (S.centreBound Cq c.dataPairs) • S.coordDerivationScaled (S.scaleExponent s0 M) p) := by
      rw [smul_smul, smul_smul, ht]; congr 1; ring
    rw [e1]
    exact smul_mem_logDerivations' (H.X_CT_smul_coordDerivationScaled_mem_chartLogDerivations p) ((S.chartScaledHenselization c _).mul_mem hK1 (H.X_C_mul_up_ev_fp_mem_R_Mv p))
  have hLV0 : omegaLinearPart S Ch s0 M t ∈ S.chartLogDerivations c (S.scaleExponent s0 M) := by
    refine H.omegaLinearPart_mem_chartLogDerivations t (fun i hi => ?_) fun l l' hl hl' => ?_
    · rw [ht, show S.liftedMonomial (M - e - Ch.scaleConstant - S.centreBound Cq c.dataPairs) * S.liftedMonomial (S.centreBound Cq c.dataPairs) * S.liftedMonomial Ch.scaleConstant * S.residueEvalInv (S.derivParamLogResidue i) =
        S.liftedMonomial (M - e - Ch.scaleConstant - S.centreBound Cq c.dataPairs) * S.liftedMonomial (S.centreBound Cq c.dataPairs) * (S.liftedMonomial Ch.scaleConstant * S.residueEvalInv (S.derivParamLogResidue i)) by ring]
      exact (S.chartScaledHenselization c _).mul_mem ((S.chartScaledHenselization c _).mul_mem hK1 hXT) (H.X_C_mul_up_derivParamLogResidue_mem_R_Mv hi)
    · rw [hMv l hl, hMv l' hl', sub_self, X_zero H.isStd H.b2L1, mul_one, ht,
        show S.liftedMonomial (M - e - Ch.scaleConstant - S.centreBound Cq c.dataPairs) * S.liftedMonomial (S.centreBound Cq c.dataPairs) * S.liftedMonomial Ch.scaleConstant * Ch.derivParamExpansionBlock l l' =
        S.liftedMonomial (M - e - Ch.scaleConstant - S.centreBound Cq c.dataPairs) * S.liftedMonomial (S.centreBound Cq c.dataPairs) * (S.liftedMonomial Ch.scaleConstant * Ch.derivParamExpansionBlock l l') by ring]
      exact (S.chartScaledHenselization c _).mul_mem ((S.chartScaledHenselization c _).mul_mem hK1 hXT) (H.X_C_mul_Bco_mem_R_Mv l l')
  have hElc : ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) →
      t * S.liftedMonomial (-(S.scaleExponent s0 M l)) * S.residueEvalInv (S.derivParamResidue l) = S.residueEvalInv (S.frame.valuePow (-e) * S.derivParamResidue l) := by
    intro l hl
    rw [hMv l hl, ht_def, ← X_add H.isStd H.b2L1 ((divisibleValueGroup S.residueField).sub_mem hMG heG) ((divisibleValueGroup S.residueField).neg_mem hMG),
      show M - e + -M = -e by ring]
    unfold StrictHenselianSetting.liftedMonomial
    rw [up_mul H.b2L1 H.isStd (xpow_mem_Ka H.isStd ((divisibleValueGroup S.residueField).neg_mem heG)) (mem_Ka_of_mem_residueField (El_mem_residueField H.isStd l))]
  have hLEl : omegaConstantPart S s0 M t ∈ S.chartLogDerivations c (S.scaleExponent s0 M) := by
    refine H.omegaConstantPart_mem_chartLogDerivations t fun l hl => ?_
    rw [hElc l hl]
    refine H.up_mem_R_Mv ?_
    by_cases h0 : S.derivParamResidue l = 0
    · rw [h0, mul_zero]; exact (c.stageRing S.extendedTower.numBlocks).zero_mem
    · exact xpow_neg_mul_mem_R_J_of_monoUnit H.isStd H.c1L7 H.isChart H.b2L1 le_rfl (H.monoUnit_of_mem_monomialUnitList (Or.inr (Or.inl ⟨l, hl, rfl⟩)) h0) heG
        (H.xpow_addValReal_El_sub_minParamResidueValuation_mem_R_zero hA hl h0)
  have hellc : ∀ i : Fin S.dim, t * S.residueEvalInv (S.monomialLogDerivative (S.scaleExponent s0 M i)) ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) := by
    intro i
    have hCCT := (divisibleValueGroup S.residueField).add_mem hCG hTG
    have e2 : t * S.residueEvalInv (S.monomialLogDerivative (S.scaleExponent s0 M i)) = S.liftedMonomial (M - e - Ch.scaleConstant - S.centreBound Cq c.dataPairs) *
        S.residueEvalInv (S.frame.valuePow (Ch.scaleConstant + S.centreBound Cq c.dataPairs) * S.monomialLogDerivative (S.scaleExponent s0 M i)) := by
      rw [up_mul H.b2L1 H.isStd (xpow_mem_Ka H.isStd hCCT) (H.ell_mem_Ka (H.forall_Mv_mem_divisibleValueGroup i)), ← mul_assoc]
      show _ = S.liftedMonomial _ * S.liftedMonomial (Ch.scaleConstant + S.centreBound Cq c.dataPairs) * _
      rw [← X_add H.isStd H.b2L1 hK1G hCCT, ht_def]; congr 2; ring
    rw [e2]
    exact (S.chartScaledHenselization c _).mul_mem hK1 (H.up_mem_R_Mv (H.xpow_C_add_CT_mul_ell_mem_R_J (H.Mv_mem_divisibleValueGroup_and_Lat i).2))
  have hLell : rescalingCorrectionPart S s0 M t ∈ S.chartLogDerivations c (S.scaleExponent s0 M) := H.rescalingCorrectionPart_mem_chartLogDerivations t hellc
  have hrR : S.liftedMonomial (M - e - Ch.scaleConstant - S.centreBound Cq c.dataPairs) * S.liftedMonomial M ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) := (S.chartScaledHenselization c _).mul_mem hK1 hXM
  have hLam : S.liftedMonomial (-(S.goodnessExponent s0 M)) • S.normalizedDerivation ∈ S.chartLogDerivations c (S.scaleExponent s0 M) := by
    rw [hV]
    exact add_mem_logDerivations' (sub_mem_logDerivations' (add_mem_logDerivations' (add_mem_logDerivations' hLtau hLV0) hLEl) hLell) (smul_mem_logDerivations' hW0 hrR)
  refine ⟨hLam, Or.inl ⟨S.scaledParam (S.scaleExponent s0 M) l0, H.omega_mem_R l0, fun hlt => ?_⟩⟩

  have hR := H.isHenselianLocalAt_R_Mv
  have hVω : S.liftedMonomial (-(S.goodnessExponent s0 M)) • S.normalizedDerivation ∈ S.chartLogDerivations c (S.scaleExponent s0 M) := hLam
  obtain ⟨hV0ω, hElω, hellω⟩ := H.omegaLinearPart_omegaConstantPart_apply_omega (t := t) hl0
  have htau0 : (t • residueDerivationLift S s0 M) (S.scaledParam (S.scaleExponent s0 M) l0) = 0 := by
    rw [Derivation.smul_apply, H.residueDerivationLift_apply_omega, smul_zero]
  have hval : (S.liftedMonomial (-(S.goodnessExponent s0 M)) • S.normalizedDerivation) (S.scaledParam (S.scaleExponent s0 M) l0) =
      (omegaLinearPart S Ch s0 M t (S.scaledParam (S.scaleExponent s0 M) l0) - rescalingCorrectionPart S s0 M t (S.scaledParam (S.scaleExponent s0 M) l0) +
        (S.liftedMonomial (M - e - Ch.scaleConstant - S.centreBound Cq c.dataPairs) * S.liftedMonomial M) * W0 (S.scaledParam (S.scaleExponent s0 M) l0)) +
      S.residueEvalInv (S.frame.valuePow (-e) * S.derivParamResidue l0) := by
    rw [hV, Derivation.add_apply, Derivation.sub_apply, Derivation.add_apply, Derivation.add_apply, htau0,
      Derivation.smul_apply, smul_eq_mul, hElω, hElc l0 hl0]
    ring

  have hA1 : omegaLinearPart S Ch s0 M t (S.scaledParam (S.scaleExponent s0 M) l0) ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) ∧
      omegaLinearPart S Ch s0 M t (S.scaledParam (S.scaleExponent s0 M) l0) ∈ S.positiveValuationSet := by
    rw [hV0ω]
    refine sum_mem_and_mem_pw_of_isHenselianLocalAt hR _ _ fun l' _ => ?_
    split_ifs with hl'
    · have hco : t * S.liftedMonomial (S.scaleExponent s0 M l' - S.scaleExponent s0 M l0) * Ch.derivParamExpansionBlock l0 l' ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) := by
        have := hLV0
        rw [hMv l0 hl0, hMv l' hl', sub_self, X_zero H.isStd H.b2L1, mul_one, ht,
          show S.liftedMonomial (M - e - Ch.scaleConstant - S.centreBound Cq c.dataPairs) * S.liftedMonomial (S.centreBound Cq c.dataPairs) * S.liftedMonomial Ch.scaleConstant * Ch.derivParamExpansionBlock l0 l' =
          S.liftedMonomial (M - e - Ch.scaleConstant - S.centreBound Cq c.dataPairs) * S.liftedMonomial (S.centreBound Cq c.dataPairs) * (S.liftedMonomial Ch.scaleConstant * Ch.derivParamExpansionBlock l0 l') by ring]
        exact (S.chartScaledHenselization c _).mul_mem ((S.chartScaledHenselization c _).mul_mem hK1 hXT) (H.X_C_mul_Bco_mem_R_Mv l0 l')
      exact ⟨(S.chartScaledHenselization c _).mul_mem hco (H.omega_mem_R l'), mul_mem_pw_left_of_isHenselianLocalAt hR hco (H.omega_mem_R l') (H.omega_mem_Pw l')⟩
    · exact ⟨(S.chartScaledHenselization c _).zero_mem, zero_mem_pw_of_isHenselianLocalAt hR⟩
  have hA2 : rescalingCorrectionPart S s0 M t (S.scaledParam (S.scaleExponent s0 M) l0) ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) ∧
      rescalingCorrectionPart S s0 M t (S.scaledParam (S.scaleExponent s0 M) l0) ∈ S.positiveValuationSet := by
    rw [hellω]
    exact ⟨(S.chartScaledHenselization c _).mul_mem (hellc l0) (H.omega_mem_R l0), mul_mem_pw_left_of_isHenselianLocalAt hR (hellc l0) (H.omega_mem_R l0) (H.omega_mem_Pw l0)⟩
  have hpos : 0 < 2 * M - e - (Ch.scaleConstant + S.centreBound Cq c.dataPairs) := by
    have h1 := H.choiceM.2.2.2.2.2.2.2.2.1 hA
    have h2 := H.choiceM.2.2.2.2.2.1
    rw [heA, nu_eq_coe_addValReal hE0, ← heR] at h1
    have h1' : e + (Ch.scaleConstant + S.centreBound Cq c.dataPairs) < M := by exact_mod_cast h1
    linarith
  have hXsmall : S.liftedMonomial (M - e - Ch.scaleConstant - S.centreBound Cq c.dataPairs) * S.liftedMonomial M ∈ S.positiveValuationSet := by
    rw [← X_add H.isStd H.b2L1 hK1G hMG]
    exact H.X_mem_Pw_of_pos ((divisibleValueGroup S.residueField).add_mem hK1G hMG) (by linarith)
  have hA3 : (S.liftedMonomial (M - e - Ch.scaleConstant - S.centreBound Cq c.dataPairs) * S.liftedMonomial M) * W0 (S.scaledParam (S.scaleExponent s0 M) l0) ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) ∧
      (S.liftedMonomial (M - e - Ch.scaleConstant - S.centreBound Cq c.dataPairs) * S.liftedMonomial M) * W0 (S.scaledParam (S.scaleExponent s0 M) l0) ∈ S.positiveValuationSet :=
    ⟨(S.chartScaledHenselization c _).mul_mem hrR (hW0.1 _ (H.omega_mem_R l0)),
      mul_mem_pw_right_of_isHenselianLocalAt hR (hW0.1 _ (H.omega_mem_R l0)) hrR hXsmall⟩
  have hsmall := add_mem_pw_of_isHenselianLocalAt hR ((S.chartScaledHenselization c _).sub_mem hA1.1 hA2.1) (sub_mem_pw_of_isHenselianLocalAt hR hA1.1 hA1.2 hA2.1 hA2.2) hA3.1 hA3.2
  have hEm : S.frame.valuePow (-e) * S.derivParamResidue l0 ∈ c.stageRing S.extendedTower.numBlocks :=
    xpow_neg_mul_mem_R_J_of_monoUnit H.isStd H.c1L7 H.isChart H.b2L1 le_rfl (H.monoUnit_of_mem_monomialUnitList (Or.inr (Or.inl ⟨l0, hl0, rfl⟩)) hE0) heG (H.xpow_addValReal_El_sub_minParamResidueValuation_mem_R_zero hA hl0 hE0)
  have hUR : S.residueEvalInv (S.frame.valuePow (-e) * S.derivParamResidue l0) ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) := H.up_mem_R_Mv hEm
  have hVR : (S.liftedMonomial (-(S.goodnessExponent s0 M)) • S.normalizedDerivation) (S.scaledParam (S.scaleExponent s0 M) l0) ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) := hLam.1 _ (H.omega_mem_R l0)
  have hUPw : S.residueEvalInv (S.frame.valuePow (-e) * S.derivParamResidue l0) ∈ S.positiveValuationSet := by
    have : S.residueEvalInv (S.frame.valuePow (-e) * S.derivParamResidue l0) = (S.liftedMonomial (-(S.goodnessExponent s0 M)) • S.normalizedDerivation) (S.scaledParam (S.scaleExponent s0 M) l0) -
        (omegaLinearPart S Ch s0 M t (S.scaledParam (S.scaleExponent s0 M) l0) - rescalingCorrectionPart S s0 M t (S.scaledParam (S.scaleExponent s0 M) l0) +
          (S.liftedMonomial (M - e - Ch.scaleConstant - S.centreBound Cq c.dataPairs) * S.liftedMonomial M) * W0 (S.scaledParam (S.scaleExponent s0 M) l0)) := by
      rw [hval]; ring
    rw [this]
    exact sub_mem_pw_of_isHenselianLocalAt hR hVR hlt ((S.chartScaledHenselization c _).add_mem ((S.chartScaledHenselization c _).sub_mem hA1.1 hA2.1) hA3.1) hsmall
  have hn : ‖S.frame.valuePow (-e) * S.derivParamResidue l0‖ = 1 := by
    rw [heR]; exact norm_xpow_neg_addValReal_mul_eq_one H.isStd hE0 (addValReal_mem_divisibleValueGroup' (El_mem_residueField H.isStd l0) hE0)
  have : ‖S.residueEval (S.residueEvalInv (S.frame.valuePow (-e) * S.derivParamResidue l0))‖ < 1 := hUPw
  rw [ev_up H.b2L1 (H.mem_Ka_of_mem_R_J hEm), hn] at this
  exact lt_irrefl _ this

end GoodnessData

end Foliation.Curves.LocalToGlobal
