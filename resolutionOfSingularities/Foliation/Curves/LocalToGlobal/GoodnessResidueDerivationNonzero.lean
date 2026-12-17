import Foliation.Curves.LocalToGlobal.GoodnessBlockResiduesZero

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

theorem isGoodDerivation_of_lift_good {θ' : Derivation k (S.extendedTower.stageField S.frame S.extendedTower.numBlocks) (S.extendedTower.stageField S.frame S.extendedTower.numBlocks)} (V1 : Derivation k E E)
    (hV1 : ∀ a ∈ algClosureInCompletion S.residueField, V1 (S.residueEvalInv a) = S.residueEvalInv (derivationToFun θ' a)) (hG : c.IsGoodDerivation θ') :
    S.IsGoodDerivation (S.chartScaledHenselization c (S.scaleExponent s0 M)) V1 := by
  have hLK : ∀ s : S.extendedTower.stageField S.frame S.extendedTower.numBlocks, (s : Ω) ∈ algClosureInCompletion S.residueField := fun s =>
    (SetLike.ext_iff.1 (L_J_eq_Ka H.isStd) _).1 s.2
  rcases hG with ⟨s, hsR, hs⟩ | hG
  · refine Or.inl ⟨S.residueEvalInv s, H.up_mem_R_Mv hsR, ?_⟩
    rw [hV1 s (hLK s), derivationToFun_eq_of_mem θ' s.2, ev_up H.b2L1 (hLK _)]
    exact hs
  · refine Or.inr fun n => ?_
    obtain ⟨s, hsm, hsn⟩ := hG n
    have iter : ∀ m, (⇑V1)^[m] (S.residueEvalInv s) = S.residueEvalInv (((⇑θ')^[m] s : S.extendedTower.stageField S.frame S.extendedTower.numBlocks) : Ω) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih, hV1 _ (hLK _), derivationToFun_eq_of_mem θ' (Subtype.prop _),
          Function.iterate_succ_apply']
    refine ⟨S.residueEvalInv s, H.up_mem_R_Mv hsm.1, by rw [ev_up H.b2L1 (hLK s)]; exact hsm.2, fun hmem => hsn ?_⟩
    rw [iter n] at hmem
    have := Foliation.Curves.LocalToGlobal.residueEval_mem_idealSpanNormLtOneSq H.isStd H.R_Mv_le_Osh (fun h hh => H.ev_mem_R_J_of_mem_R hh) hmem
    rwa [ev_up H.b2L1 (hLK _)] at this

theorem exists_good_scaled_residueDerivation_of_paramResiduesZeroAndResidueDerivationNeZero (hB1 : S.ParamResiduesZeroAndResidueDerivationNeZero) (hout : S.HasGoodResidueDerivation c γT) :
    γT ∈ divisibleValueGroup S.residueField ∧ ∃ θ' : Derivation k (S.extendedTower.stageField S.frame S.extendedTower.numBlocks) (S.extendedTower.stageField S.frame S.extendedTower.numBlocks),
      θ' ∈ c.logDerivations ∧ c.IsGoodDerivation θ' ∧ ∀ a ∈ algClosureInCompletion S.residueField, derivationToFun θ' a = S.frame.valuePow (-γT) * derivationToFun S.residueDerivation a := by
  obtain ⟨γC, hγCG, -, hγT, θ, hθe, hθLam, hθG⟩ := hout
  have haS := maxFrameCoeff_ne_zero S.frame S.residueDerivation
  have hmon : c.IsMonomialTimesUnit S.extendedTower.numBlocks (addValReal S.residueDerivationLeadingCoeff) S.residueDerivationLeadingCoeff :=
    H.monoUnit_of_mem_monomialUnitList (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hB1, rfl⟩))))) haS
  have hvG : addValReal S.residueDerivationLeadingCoeff ∈ divisibleValueGroup S.residueField := mem_divisibleValueGroup_of_mem_Lat H.isChart hmon.2.1
  have hγTG : γT ∈ divisibleValueGroup S.residueField := by rw [hγT]; exact (divisibleValueGroup S.residueField).add_mem hγCG hvG
  refine ⟨hγTG, ?_⟩
  set u := S.frame.valuePow (-addValReal S.residueDerivationLeadingCoeff) * S.residueDerivationLeadingCoeff with hu
  have huR : u ∈ c.stageRing S.extendedTower.numBlocks := hmon.2.2.1
  have hun : ‖u‖ = 1 := norm_xpow_neg_addValReal_mul_eq_one H.isStd haS hvG
  have huL : u ∈ S.extendedTower.stageField S.frame S.extendedTower.numBlocks := mem_L_J_of_mem_Ka H.isStd H.c1L7 H.isChart H.b2L1 (H.mem_Ka_of_mem_R_J huR)
  let uL : S.extendedTower.stageField S.frame S.extendedTower.numBlocks := ⟨u, huL⟩
  refine ⟨uL • θ, ⟨fun s hs => ?_, fun i s hs => ?_⟩, ?_, fun a ha => ?_⟩
  · rw [Derivation.smul_apply, smul_eq_mul]; push_cast
    exact (c.stageRing S.extendedTower.numBlocks).mul_mem huR (hθLam.1 s hs)
  · obtain ⟨g, hg, hgx⟩ := hθLam.2 i s hs
    refine ⟨u * g, (c.stageRing S.extendedTower.numBlocks).mul_mem huR hg, ?_⟩
    rw [Derivation.smul_apply, smul_eq_mul]; push_cast
    rw [hgx]; ring
  · exact (H.c1L12 S.extendedTower (isTower_T' H.isStd) c H.isChart θ hθLam).2 uL huR hun |>.1 hθG
  · have haL : a ∈ S.extendedTower.stageField S.frame S.extendedTower.numBlocks := mem_L_J_of_mem_Ka H.isStd H.c1L7 H.isChart H.b2L1 ha
    rw [derivationToFun_eq_of_mem _ haL, Derivation.smul_apply, smul_eq_mul]; push_cast
    rw [hθe ⟨a, haL⟩, hγT, neg_add, xpow_add H.isStd ((divisibleValueGroup S.residueField).neg_mem hγCG) ((divisibleValueGroup S.residueField).neg_mem hvG)]
    show S.frame.valuePow (-addValReal S.residueDerivationLeadingCoeff) * S.residueDerivationLeadingCoeff * (S.frame.valuePow (-γC) * derivationToFun S.residueDerivation a / S.residueDerivationLeadingCoeff) = _
    have haS' : S.residueDerivationLeadingCoeff ≠ 0 := haS
    field_simp

theorem isGoodChartLogDerivation_X_neg_gam_smul_normalizedDerivation_of_paramResiduesZeroAndResidueDerivationNeZero (hB1 : S.ParamResiduesZeroAndResidueDerivationNeZero) (hout : S.HasGoodResidueDerivation c γT) :
    S.IsGoodChartLogDerivation c (S.scaleExponent s0 M) (S.liftedMonomial (-(S.goodnessExponent s0 M)) • S.normalizedDerivation) := by
  classical
  have hB : S.NoNonzeroParamResidue := hB1.1
  rw [H.gam_eq_s0_of_noNonzeroParamResidue hB]
  obtain ⟨hγTG, θ', hθ'L, hθ'G, hθ'v⟩ := H.exists_good_scaled_residueDerivation_of_paramResiduesZeroAndResidueDerivationNeZero hB1 hout
  obtain ⟨W0, hW0, hV⟩ := H.X_neg_smul_normalizedDerivation_decomposition_of_noNonzeroParamResidue hB
  have hXγF := X_mem_liftFieldAlgClosure H.isStd H.b2L1 ((divisibleValueGroup S.residueField).neg_mem hγTG)
  set D := S.liftedMonomial (-γT) • residueDerivationLift S s0 M with hD
  have hDlift : IsLiftOfResidueMap S D (derivationToFun θ') := by
    intro h hh
    have hl := H.residueDerivationLift_isLiftOfResidueMap h hh
    refine ⟨by rw [hD, Derivation.smul_apply, smul_eq_mul]; exact mul_mem_liftFieldAlgClosure' H.b2L1 hXγF hl.1, ?_⟩
    rw [hD, Derivation.smul_apply, smul_eq_mul, H.isStd.residueEval_mul _ hXγF.1 _ hl.1.1,
      ev_X H.isStd H.b2L1 ((divisibleValueGroup S.residueField).neg_mem hγTG), hl.2, hθ'v _ (ev_mem_Ka_of_mem_liftFieldAlgClosure H.b2L1 H.isStd hh)]
  have hDω : ∀ j, D (S.scaledParam (S.scaleExponent s0 M) j) = 0 := fun j => by
    rw [hD, Derivation.smul_apply, H.residueDerivationLift_apply_omega, smul_zero]
  have hDL : D ∈ S.chartLogDerivations c (S.scaleExponent s0 M) := H.mem_chartLogDerivations_of_isLiftOfResidueMap hDlift hθ'L hDω
  have hDup : ∀ a ∈ algClosureInCompletion S.residueField, D (S.residueEvalInv a) = S.residueEvalInv (derivationToFun θ' a) := fun a ha =>
    isLiftOfResidueMap_apply_up H.isStd H.c1L7 H.isChart H.b2L1 hDlift ha
  have hellc : ∀ i : Fin S.dim, S.liftedMonomial (-γT) * S.residueEvalInv (S.monomialLogDerivative (S.scaleExponent s0 M i)) ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) := by
    intro i
    have hN := (H.Mv_mem_divisibleValueGroup_and_Lat i).2
    have hNG := (H.Mv_mem_divisibleValueGroup_and_Lat i).1
    obtain ⟨g, hg, hge⟩ := exists_derivationToFun_xpow_eq_xpow_mul_of_mem_Lam H.isStd H.c1L7 H.isChart H.b2L1 hθ'L hN
    have hKN := xpow_mem_Ka H.isStd hNG
    have e1 : S.frame.valuePow (-γT) * S.monomialLogDerivative (S.scaleExponent s0 M i) = g := by
      unfold StrictHenselianSetting.monomialLogDerivative
      rw [← mul_div_assoc, ← hθ'v _ hKN, hge, mul_div_cancel_left₀ _ (xpow_ne_zero H.isStd hNG)]
    have e2 : S.liftedMonomial (-γT) * S.residueEvalInv (S.monomialLogDerivative (S.scaleExponent s0 M i)) = S.residueEvalInv g := by
      rw [← e1]; unfold StrictHenselianSetting.liftedMonomial
      rw [up_mul H.b2L1 H.isStd (xpow_mem_Ka H.isStd ((divisibleValueGroup S.residueField).neg_mem hγTG)) (H.ell_mem_Ka hNG)]
    rw [e2]; exact H.up_mem_R_Mv hg
  have hEL : rescalingCorrectionPart S s0 M (S.liftedMonomial (-γT)) ∈ S.chartLogDerivations c (S.scaleExponent s0 M) := H.rescalingCorrectionPart_mem_chartLogDerivations _ hellc
  have hXR : S.liftedMonomial (M - S.errorExponent Ch.scaleConstant (S.centreBound Cq c.dataPairs) s0 - s0) ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) := H.X_mem_R_Mv (H.remainder_exponent_admissible_of_noNonzeroParamResidue hB).2.1
  by_cases hlt : S.minSlope < (γT : EReal)
  ·
    have hs : (s0 : EReal) = S.minSlope := by rw [H.choiceM.2.2.2.2.1 hB1]; exact min_eq_left hlt.le
    have hsr : S.minSlope.toReal = s0 := by rw [← hs]; rfl
    set W1 := D - rescalingCorrectionPart S s0 M (S.liftedMonomial (-γT)) with hW1
    have hW1L : W1 ∈ S.chartLogDerivations c (S.scaleExponent s0 M) := sub_mem_logDerivations' hDL hEL
    have hXs : S.liftedMonomial (-s0) = S.liftedMonomial (γT - s0) * S.liftedMonomial (-γT) := by
      rw [← X_add H.isStd H.b2L1 ((divisibleValueGroup S.residueField).sub_mem hγTG H.s0_mem_divisibleValueGroup) ((divisibleValueGroup S.residueField).neg_mem hγTG)]; congr 1; ring
    have hV' : S.liftedMonomial (-s0) • S.normalizedDerivation = omegaLinearPart S Ch s0 M (S.liftedMonomial (-s0)) +
        ∑ i : Fin 2, S.liftedMonomial (![γT - s0, M - S.errorExponent Ch.scaleConstant (S.centreBound Cq c.dataPairs) s0 - s0] i) • (![W1, W0] i) := by
      rw [hV, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hW1, hD, smul_sub, smul_smul, ← hXs, ← rescalingCorrectionPart_mul, ← hXs]
      abel
    have hpos : 0 < γT - s0 := by
      have : (s0 : EReal) < γT := hs ▸ hlt
      have := EReal.coe_lt_coe_iff.1 this; linarith
    have hN : ∀ i : Fin 2, (![γT - s0, M - S.errorExponent Ch.scaleConstant (S.centreBound Cq c.dataPairs) s0 - s0] i) ∈ c.lattice ∧
        S.frame.valuePow (![γT - s0, M - S.errorExponent Ch.scaleConstant (S.centreBound Cq c.dataPairs) s0 - s0] i) ∈ c.stageRing 0 ∧
        0 < ![γT - s0, M - S.errorExponent Ch.scaleConstant (S.centreBound Cq c.dataPairs) s0 - s0] i := by
      intro i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        refine ⟨c.lattice.sub_mem (H.constants_mem_Lat.2.2.2.2.2.1 hB1) H.s0_mem_Lat, ?_, hpos⟩
        have := H.xpow_gammaT_sub_minSlope_mem_R_zero hB hB1 hlt; rwa [hsr] at this
      · simpa using H.remainder_exponent_admissible_of_noNonzeroParamResidue hB
    have hW : ∀ i : Fin 2, (![W1, W0] i) ∈ S.chartLogDerivations c (S.scaleExponent s0 M) := by
      intro i; fin_cases i
      · simpa using hW1L
      · simpa using hW0
    rw [hV']
    refine ⟨add_mem_logDerivations' (H.V0_mem_chartLogDerivations hB) (sum_mem_logDerivations' _ _ fun i _ => smul_mem_logDerivations' (hW i) (H.X_mem_R_Mv (hN i).2.1)), ?_⟩
    exact (H.isGoodDerivation_add_sum_X_smul_iff (H.V0_mem_chartLogDerivations hB) _ _ hW hN).1 (H.V0_isGoodDerivation_of_eq_minSlope hB hs)
  ·
    have hs : s0 = γT := by
      have := H.choiceM.2.2.2.2.1 hB1
      rw [min_eq_right (not_lt.1 hlt)] at this
      exact EReal.coe_eq_coe_iff.1 this
    subst hs
    set V1 := D + omegaLinearPart S Ch s0 M (S.liftedMonomial (-s0)) - rescalingCorrectionPart S s0 M (S.liftedMonomial (-s0)) with hV1
    have hV1L : V1 ∈ S.chartLogDerivations c (S.scaleExponent s0 M) := sub_mem_logDerivations' (add_mem_logDerivations' hDL (H.V0_mem_chartLogDerivations hB)) hEL
    have hV1up : ∀ a ∈ algClosureInCompletion S.residueField, V1 (S.residueEvalInv a) = S.residueEvalInv (derivationToFun θ' a) := by
      intro a ha
      rw [hV1, Derivation.sub_apply, Derivation.add_apply, hDup a ha, H.V0_apply_of_mem_liftFieldAlgClosure _ (up_mem_liftFieldAlgClosure H.b2L1 ha),
        H.rescalingCorrectionPart_apply_of_mem_liftFieldAlgClosure _ (up_mem_liftFieldAlgClosure H.b2L1 ha), add_zero, sub_zero]
    have hV' : S.liftedMonomial (-s0) • S.normalizedDerivation = V1 +
        ∑ i : Fin 1, S.liftedMonomial ((fun _ => M - S.errorExponent Ch.scaleConstant (S.centreBound Cq c.dataPairs) s0 - s0) i) • ((fun _ => W0) i) := by
      rw [hV, Fin.sum_univ_one, hV1, hD]
    rw [hV']
    refine ⟨add_mem_logDerivations' hV1L (by rw [Fin.sum_univ_one]; exact smul_mem_logDerivations' hW0 hXR), ?_⟩
    exact (H.isGoodDerivation_add_sum_X_smul_iff hV1L _ _ (fun _ => hW0) fun _ => H.remainder_exponent_admissible_of_noNonzeroParamResidue hB).1 (H.isGoodDerivation_of_lift_good V1 hV1up hθ'G)

end GoodnessData

end Foliation.Curves.LocalToGlobal
