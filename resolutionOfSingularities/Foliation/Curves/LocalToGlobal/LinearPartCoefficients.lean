import Foliation.Curves.LocalToGlobal.DecompositionCoefficientsInR

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase LocalToGlobal

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

variable {S : StrictHenselianSetting k Ω E}

noncomputable def linearPartCoeff (S : StrictHenselianSetting k Ω E) (s0 M : ℝ) (j l : Fin S.dim) : Ω := by
  classical exact
  if (j : ℕ) < S.numRoots then (if l = j then S.frame.valuePow (-s0) * S.derivParamLogResidue j else 0)
  else if S.numRoots ≤ (l : ℕ) then S.frame.valuePow (S.scaleExponent s0 M l - S.scaleExponent s0 M j - s0) * S.connectionMatrix j l else 0

theorem bnab_eq_zero_or_superdiag_or_lastRow {j l : Fin S.dim} (hj : S.numRoots ≤ (j : ℕ)) (hl : S.numRoots ≤ (l : ℕ)) :
    S.connectionMatrix j l = 0 ∨ (S.block j = S.block l ∧ S.blockPosition l = S.blockPosition j + 1 ∧ S.connectionMatrix j l = 1) ∨
      (S.block j = S.block l ∧ S.blockPosition j + 1 = S.blockLength j ∧ S.blockPosition l ≠ S.blockPosition j + 1 ∧ S.connectionMatrix j l = -S.connectionCoeff l) := by
  classical
  unfold StrictHenselianSetting.connectionMatrix
  by_cases hb : S.block j = S.block l
  · rw [if_pos ⟨hj, hl, hb⟩]
    by_cases h1 : S.blockPosition l = S.blockPosition j + 1
    · exact Or.inr (Or.inl ⟨hb, h1, by rw [if_pos h1]⟩)
    · rw [if_neg h1]
      by_cases h2 : S.blockPosition j + 1 = S.blockLength j
      · exact Or.inr (Or.inr ⟨hb, h2, h1, by rw [if_pos h2]⟩)
      · exact Or.inl (by rw [if_neg h2])
  · left; rw [if_neg (fun h => hb h.2.2)]

theorem blockLength_eq_of_blk_eq {j l : Fin S.dim} (hb : S.block j = S.block l) : S.blockLength j = S.blockLength l := by
  unfold StrictHenselianSetting.blockLength; rw [hb]

theorem mv_sub_mv_eq_pos_sub_mul {s0 M : ℝ} {j l : Fin S.dim} (hj : S.numRoots ≤ (j : ℕ)) (hl : S.numRoots ≤ (l : ℕ)) :
    S.scaleExponent s0 M l - S.scaleExponent s0 M j = ((S.blockPosition l : ℝ) - S.blockPosition j) * s0 := by
  unfold StrictHenselianSetting.scaleExponent
  rw [if_neg (by omega), if_neg (by omega)]; ring

namespace GoodnessData

variable {Ch : ExpansionChoices S} {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {s0 M γT : ℝ}
variable (H : GoodnessData S Ch Cq c s0 M γT)
include H

theorem xpow_neg_mul_derivParamLogResidue_mem (hB : S.NoNonzeroParamResidue) {i : Fin S.dim} (hi : (i : ℕ) < S.numRoots) :
    S.frame.valuePow (-s0) * S.derivParamLogResidue i ∈ c.stageRing S.extendedTower.numBlocks := by
  by_cases h0 : S.derivParamLogResidue i = 0
  · rw [h0, mul_zero]; exact (c.stageRing S.extendedTower.numBlocks).zero_mem
  · exact xpow_neg_mul_mem_R_J_of_monoUnit H.isStd H.c1L7 H.isChart H.b2L1 le_rfl (H.monoUnit_of_mem_monomialUnitList (Or.inl ⟨i, hi, rfl⟩) h0) H.s0_mem_divisibleValueGroup (H.xpow_addValReal_derivParamLogResidue_sub_s0_mem_R_zero hB hi h0)

theorem xpow_neg_mul_alpha_mem (hB : S.NoNonzeroParamResidue) {l : Fin S.dim} (hl : S.numRoots ≤ (l : ℕ)) :
    S.frame.valuePow (-(((S.blockLength l : ℝ) - S.blockPosition l) * s0)) * S.connectionCoeff l ∈ c.stageRing S.extendedTower.numBlocks := by
  by_cases h0 : S.connectionCoeff l = 0
  · rw [h0, mul_zero]; exact (c.stageRing S.extendedTower.numBlocks).zero_mem
  · have hN : ((S.blockLength l : ℝ) - S.blockPosition l) * s0 ∈ divisibleValueGroup S.residueField := by
      have := intCast_mul_mem_divisibleValueGroup H.s0_mem_divisibleValueGroup ((S.blockLength l : ℤ) - S.blockPosition l); push_cast at this; exact this
    exact xpow_neg_mul_mem_R_J_of_monoUnit H.isStd H.c1L7 H.isChart H.b2L1 le_rfl (H.monoUnit_of_mem_monomialUnitList (Or.inr (Or.inr (Or.inr (Or.inl ⟨hB, l, hl, rfl⟩)))) h0)
      hN (H.xpow_addValReal_alpha_sub_mul_s0_mem_R_zero hB hl h0)

theorem linearPartCoeff_mem (hB : S.NoNonzeroParamResidue) (j l : Fin S.dim) : linearPartCoeff S s0 M j l ∈ c.stageRing S.extendedTower.numBlocks := by
  classical
  unfold linearPartCoeff
  split_ifs with hj hlj hl
  · subst hlj; exact H.xpow_neg_mul_derivParamLogResidue_mem hB hj
  · exact (c.stageRing S.extendedTower.numBlocks).zero_mem
  · have hj' : S.numRoots ≤ (j : ℕ) := by omega
    rcases bnab_eq_zero_or_superdiag_or_lastRow hj' hl with h | ⟨hb, hp, h⟩ | ⟨hb, hq, -, h⟩
    · rw [h, mul_zero]; exact (c.stageRing S.extendedTower.numBlocks).zero_mem
    · rw [h, mul_one, mv_sub_mv_eq_pos_sub_mul hj' hl, hp]
      push_cast
      rw [show ((S.blockPosition j : ℝ) + 1 - S.blockPosition j) * s0 - s0 = 0 by ring, xpow_zero H.isStd]
      exact (c.stageRing S.extendedTower.numBlocks).one_mem
    · rw [h, mv_sub_mv_eq_pos_sub_mul hj' hl, blockLength_eq_of_blk_eq hb] at *
      have e : ((S.blockPosition l : ℝ) - S.blockPosition j) * s0 - s0 = -(((S.blockLength l : ℝ) - S.blockPosition l) * s0) := by
        have : (S.blockPosition j : ℝ) + 1 = S.blockLength l := by exact_mod_cast hq
        linear_combination (-s0) * this
      rw [e, mul_neg]
      exact (c.stageRing S.extendedTower.numBlocks).neg_mem (H.xpow_neg_mul_alpha_mem hB hl)
  · exact (c.stageRing S.extendedTower.numBlocks).zero_mem

theorem bco_eq_up_bnab (hB : S.NoNonzeroParamResidue) {l l' : Fin S.dim} (hl : S.numRoots ≤ (l : ℕ)) (hl' : S.numRoots ≤ (l' : ℕ)) :
    Ch.derivParamExpansionBlock l l' = S.residueEvalInv (S.connectionMatrix l l') := by
  have hF : Ch.derivParamExpansionBlock l l' ∈ S.liftFieldAlgClosure := H.isOK.coeffs_mem.2.2.2.2 l l'
  rw [← (H.b2D6 hB).2 l l' hl hl', up_ev H.b2L1 H.isStd hF]

theorem bnab_mem_Ka {l l' : Fin S.dim} (hl : S.numRoots ≤ (l : ℕ)) (hl' : S.numRoots ≤ (l' : ℕ)) : S.connectionMatrix l l' ∈ algClosureInCompletion S.residueField := by
  rcases bnab_eq_zero_or_superdiag_or_lastRow hl hl' with h | ⟨-, -, h⟩ | ⟨-, -, -, h⟩ <;> rw [h]
  · exact (algClosureInCompletion S.residueField).zero_mem
  · exact (algClosureInCompletion S.residueField).one_mem
  · exact (algClosureInCompletion S.residueField).neg_mem (mem_Ka_of_mem_residueField (H.isStd.connectionCoeff_mem l'))

theorem x_neg_mul_up_derivParamLogResidue_eq {i : Fin S.dim} (hi : (i : ℕ) < S.numRoots) :
    S.liftedMonomial (-s0) * S.residueEvalInv (S.derivParamLogResidue i) = S.residueEvalInv (linearPartCoeff S s0 M i i) := by
  have hab := mem_Ka_of_mem_residueField (derivParamLogResidue_mem_residueField H.isStd hi)
  unfold linearPartCoeff; rw [if_pos hi, if_pos rfl, up_mul H.b2L1 H.isStd (xpow_mem_Ka H.isStd ((divisibleValueGroup S.residueField).neg_mem H.s0_mem_divisibleValueGroup)) hab]; rfl

theorem x_neg_mul_x_mul_bco_eq (hB : S.NoNonzeroParamResidue) {l l' : Fin S.dim} (hl : S.numRoots ≤ (l : ℕ)) (hl' : S.numRoots ≤ (l' : ℕ)) :
    S.liftedMonomial (-s0) * S.liftedMonomial (S.scaleExponent s0 M l' - S.scaleExponent s0 M l) * Ch.derivParamExpansionBlock l l' = S.residueEvalInv (linearPartCoeff S s0 M l l') := by
  have hG1 := (divisibleValueGroup S.residueField).neg_mem H.s0_mem_divisibleValueGroup
  have hG2 := (divisibleValueGroup S.residueField).sub_mem (H.forall_Mv_mem_divisibleValueGroup l') (H.forall_Mv_mem_divisibleValueGroup l)
  unfold linearPartCoeff; rw [if_neg (by omega), if_pos hl', H.bco_eq_up_bnab hB hl hl']
  rw [← X_add H.isStd H.b2L1 hG1 hG2, show -s0 + (S.scaleExponent s0 M l' - S.scaleExponent s0 M l) = S.scaleExponent s0 M l' - S.scaleExponent s0 M l - s0 by ring]
  have hG3 : S.scaleExponent s0 M l' - S.scaleExponent s0 M l - s0 ∈ divisibleValueGroup S.residueField := (divisibleValueGroup S.residueField).sub_mem hG2 H.s0_mem_divisibleValueGroup
  unfold StrictHenselianSetting.liftedMonomial
  rw [up_mul H.b2L1 H.isStd (xpow_mem_Ka H.isStd hG3) (H.bnab_mem_Ka hl hl')]

end GoodnessData

end Foliation.Curves.LocalToGlobal
