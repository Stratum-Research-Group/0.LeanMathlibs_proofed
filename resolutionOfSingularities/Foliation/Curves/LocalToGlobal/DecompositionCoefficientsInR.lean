import Foliation.Curves.LocalToGlobal.DecompositionPiecesInLambda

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

theorem mem_Ka_of_mem_R_J {a : Ω} (ha : a ∈ c.stageRing S.extendedTower.numBlocks) : a ∈ algClosureInCompletion S.residueField := (mem_Ka_and_norm_le_one_of_mem_R_J H.isStd H.c1L7 H.isChart ha).1

theorem up_mem_R_Mv {a : Ω} (ha : a ∈ c.stageRing S.extendedTower.numBlocks) : S.residueEvalInv a ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) :=
  up_mem_R H.isStd H.c1L7 H.isChart H.b2L1 le_rfl ha _

theorem X_mem_R_Mv {N : ℝ} (hN : S.frame.valuePow N ∈ c.stageRing 0) : S.liftedMonomial N ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) :=
  X_mem_R H.isStd H.c1L7 H.isChart H.b2L1 hN _

theorem mem_R_Mv_of_mem_list {h : E} (hh : h ∈ Ch.requiredList) : h ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) := by
  have hBq : IsHenselianNormalSubring S (c.stageRing S.extendedTower.numBlocks) :=
    ⟨fun a ha => mem_Ka_and_norm_le_one_of_mem_R_J H.isStd H.c1L7 H.isChart ha, isDominatedHenselianSubring_R_J H.isStd H.c1L7 H.isChart, isIntegrallyClosed_R_J H.isStd H.c1L7 H.isChart⟩
  have h0 := H.isOK.requiredConstants_spec.2 h hh (c.stageRing S.extendedTower.numBlocks) hBq H.meetsB.2.1
  have hle := H.b2L4.2 Ch.minScale (S.scaleExponent s0 M) H.minScale_mem_divisibleValueGroup H.forall_Mv_mem_divisibleValueGroup (c.stageRing S.extendedTower.numBlocks) hBq
    (fun i => mem_R_J_of_mem_R H.isStd H.c1L7 H.isChart (Nat.zero_le _) (H.xpow_Mv_sub_minScale_mem_R_zero i))
  exact hle h0

theorem X_C_mul_mem_R_Mv_of_mem_scaledListRaw {h : E} (hh : h ∈ Ch.scaledListRaw) : S.liftedMonomial Ch.scaleConstant * h ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) :=
  H.mem_R_Mv_of_mem_list (Or.inr ⟨h, hh, rfl⟩)

theorem X_C_mul_up_ev_fp_mem_R_Mv (p : S.CoordIndex) : S.liftedMonomial Ch.scaleConstant * S.residueEvalInv (S.residueEval (S.derivCoordCoeff p)) ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) :=
  H.X_C_mul_mem_R_Mv_of_mem_scaledListRaw (Or.inl ⟨p, rfl⟩)

theorem X_C_mul_up_derivParamLogResidue_mem_R_Mv {i : Fin S.dim} (hi : (i : ℕ) < S.numRoots) : S.liftedMonomial Ch.scaleConstant * S.residueEvalInv (S.derivParamLogResidue i) ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) :=
  H.X_C_mul_mem_R_Mv_of_mem_scaledListRaw (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩)))

theorem X_C_mul_Bco_mem_R_Mv (l l' : Fin S.dim) : S.liftedMonomial Ch.scaleConstant * Ch.derivParamExpansionBlock l l' ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) :=
  H.X_C_mul_mem_R_Mv_of_mem_scaledListRaw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, l', rfl⟩))))))

theorem ev_fp_mem_Ka (p : S.CoordIndex) : S.residueEval (S.derivCoordCoeff p) ∈ algClosureInCompletion S.residueField := mem_Ka_of_mem_residueField (ev_fp_mem_residueField H.isStd p)

theorem xpow_C_mul_ev_fp_mem_R_J (p : S.CoordIndex) : S.frame.valuePow Ch.scaleConstant * S.residueEval (S.derivCoordCoeff p) ∈ c.stageRing S.extendedTower.numBlocks := by
  have h := H.ev_mem_R_J_of_mem_R (H.X_C_mul_up_ev_fp_mem_R_Mv p)
  rwa [H.isStd.residueEval_mul _ (X_mem_liftFieldAlgClosure H.isStd H.b2L1 H.C_mem_divisibleValueGroup).1 _ (up_mem_liftFieldAlgClosure H.b2L1 (H.ev_fp_mem_Ka p)).1, ev_X H.isStd H.b2L1 H.C_mem_divisibleValueGroup,
    ev_up H.b2L1 (H.ev_fp_mem_Ka p)] at h

theorem exists_mem_Lam_eq_xpow_CT_mul_coordDerivation (p : S.CoordIndex) : ∃ θ ∈ c.logDerivations, ∀ h : S.extendedTower.stageField S.frame S.extendedTower.numBlocks,
    (θ h : Ω) = S.frame.valuePow (S.centreBound Cq c.dataPairs) * derivationToFun (S.coordDerivation p) (h : Ω) :=
  (H.b2L5 Cq H.cqOK).2 c H.isChart |>.2.2 H.meetsB.2.2.2.1 H.xpow_CT_mem_R_zero (fun p => H.xpow_CT_sub_rho_sub_Cq_mem_R_zero p) p

theorem xpow_C_add_CT_mul_ell_mem_R_J {N : ℝ} (hN : N ∈ c.lattice) :
    S.frame.valuePow (Ch.scaleConstant + S.centreBound Cq c.dataPairs) * S.monomialLogDerivative N ∈ c.stageRing S.extendedTower.numBlocks := by
  classical
  have hNG := mem_divisibleValueGroup_of_mem_Lat H.isChart hN
  have hNK := xpow_mem_Ka H.isStd hNG
  have hNL : S.frame.valuePow N ∈ S.extendedTower.stageField S.frame S.extendedTower.numBlocks := mem_L_J_of_mem_Ka H.isStd H.c1L7 H.isChart H.b2L1 hNK
  have hne := xpow_ne_zero H.isStd hNG
  have key : ∀ p, ∃ g ∈ c.stageRing S.extendedTower.numBlocks,
      S.frame.valuePow (S.centreBound Cq c.dataPairs) * derivationToFun (S.coordDerivation p) (S.frame.valuePow N) = S.frame.valuePow N * g := by
    intro p
    obtain ⟨θ, hθ, hθe⟩ := H.exists_mem_Lam_eq_xpow_CT_mul_coordDerivation p
    obtain ⟨g, hg, hge⟩ := exists_derivationToFun_xpow_eq_xpow_mul_of_mem_Lam H.isStd H.c1L7 H.isChart H.b2L1 hθ hN
    refine ⟨g, hg, ?_⟩
    rw [← hge, derivationToFun_eq_of_mem θ hNL, hθe]
  choose g hg hge using key
  have hsum : derivationToFun S.residueDerivation (S.frame.valuePow N) = ∑ p, S.residueEval (S.derivCoordCoeff p) * derivationToFun (S.coordDerivation p) (S.frame.valuePow N) := by
    unfold StrictHenselianSetting.residueDerivation
    rw [derivationToFun_sum_smul _ _ _ hNK]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    unfold toAlgClosureInCompletion; rw [dif_pos (H.ev_fp_mem_Ka p)]
  have e : S.frame.valuePow (Ch.scaleConstant + S.centreBound Cq c.dataPairs) * S.monomialLogDerivative N =
      ∑ p, (S.frame.valuePow Ch.scaleConstant * S.residueEval (S.derivCoordCoeff p)) * g p := by
    unfold StrictHenselianSetting.monomialLogDerivative
    rw [hsum, xpow_add H.isStd H.C_mem_divisibleValueGroup H.CT_mem_divisibleValueGroup, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have := hge p
    field_simp
    linear_combination (S.frame.valuePow Ch.scaleConstant * S.residueEval (S.derivCoordCoeff p)) * this
  rw [e]
  exact (c.stageRing S.extendedTower.numBlocks).sum_mem fun p _ => (c.stageRing S.extendedTower.numBlocks).mul_mem (H.xpow_C_mul_ev_fp_mem_R_J p) (hg p)

end GoodnessData

end Foliation.Curves.LocalToGlobal
