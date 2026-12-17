import Foliation.Curves.LocalToGlobal.LinearPartBlocks
import Foliation.Curves.Local.BoundedCase.CompanionMatrix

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

theorem exists_linearPartMatrix_pow_entry_not_norm_lt_one (hB : S.NoNonzeroParamResidue) {l0 : Fin S.dim} (hl0 : S.numRoots ≤ (l0 : ℕ))
    (hn : ‖S.frame.valuePow (-(((S.blockLength l0 : ℝ) - S.blockPosition l0) * s0)) * S.connectionCoeff l0‖ = 1) (N : ℕ) :
    ∃ j l, ¬ ‖(linearPartMatrix S s0 M ^ N) j l‖ < 1 := by
  classical
  by_contra hall
  push Not at hall
  have := H.chartRing_isLocalRing
  obtain ⟨σ, hσ, hσs⟩ := exists_block_enumeration H.isStd hB l0
  have hσinj : Function.Injective σ := fun a b hab => Fin.ext (by rw [← (hσ a).2.2, ← (hσ b).2.2, hab])
  have hqσ : ∀ a, S.blockLength (σ a) = S.blockLength l0 := fun a => blockLength_eq_of_blk_eq (hσ a).2.1
  let res := IsLocalRing.residue (c.stageRing S.extendedTower.numBlocks)
  let BR : Matrix (Fin S.dim) (Fin S.dim) (c.stageRing S.extendedTower.numBlocks) := Matrix.of fun j l => ⟨linearPartCoeff S s0 M j l, H.linearPartCoeff_mem hB j l⟩
  let φ : c.stageRing S.extendedTower.numBlocks →+* Ω := (c.stageRing S.extendedTower.numBlocks).val.toRingHom
  have hφ : φ.mapMatrix BR = linearPartMatrix S s0 M := by ext j l; rfl
  have hBR : ∀ n j l, (((BR ^ n) j l : c.stageRing S.extendedTower.numBlocks) : Ω) = (linearPartMatrix S s0 M ^ n) j l := by
    intro n j l
    have h2 : φ.mapMatrix (BR ^ n) = linearPartMatrix S s0 M ^ n := by rw [map_pow, hφ]
    exact congrFun (congrFun h2 j) l
  let Bbar : Matrix (Fin S.dim) (Fin S.dim) (IsLocalRing.ResidueField (c.stageRing S.extendedTower.numBlocks)) := res.mapMatrix BR
  have hBbarN : Bbar ^ N = 0 := by
    have e : Bbar ^ N = res.mapMatrix (BR ^ N) := (map_pow _ _ _).symm
    rw [e]
    ext j l
    show res ((BR ^ N) j l) = 0
    rw [IsLocalRing.residue_eq_zero_iff, H.mem_maximalIdeal_chartRing_iff, hBR]
    exact hall j l
  have hsupp : ∀ a m, (∀ a', σ a' ≠ m) → Bbar (σ a) m = 0 := by
    intro a m hm
    show res ⟨linearPartCoeff S s0 M (σ a) m, _⟩ = 0
    have hz : linearPartCoeff S s0 M (σ a) m = 0 := by
      unfold linearPartCoeff
      rw [if_neg (by have := (hσ a).1; omega)]
      split_ifs with hm'
      · rcases bnab_eq_zero_or_superdiag_or_lastRow (hσ a).1 hm' with h | ⟨hb, -, -⟩ | ⟨hb, -, -, -⟩
        · rw [h, mul_zero]
        · obtain ⟨a', ha'⟩ := hσs m hm' (hb.symm.trans (hσ a).2.1); exact absurd ha' (hm a')
        · obtain ⟨a', ha'⟩ := hσs m hm' (hb.symm.trans (hσ a).2.1); exact absurd ha' (hm a')
      · rfl
    have : (⟨linearPartCoeff S s0 M (σ a) m, H.linearPartCoeff_mem hB (σ a) m⟩ : c.stageRing S.extendedTower.numBlocks) = 0 := Subtype.ext hz
    rw [this, map_zero]
  let Cb : Matrix (Fin (S.blockLength l0)) (Fin (S.blockLength l0)) (IsLocalRing.ResidueField (c.stageRing S.extendedTower.numBlocks)) := Matrix.of fun a a' => Bbar (σ a) (σ a')
  have hsum : ∀ (f : Fin S.dim → IsLocalRing.ResidueField (c.stageRing S.extendedTower.numBlocks)), (∀ m, (∀ a', σ a' ≠ m) → f m = 0) →
      ∑ m, f m = ∑ a, f (σ a) := by
    intro f hf
    have e1 : ∑ a, f (σ a) = ∑ m ∈ Finset.univ.map ⟨σ, hσinj⟩, f m := by
      rw [Finset.sum_map]; rfl
    rw [e1]
    refine (Finset.sum_subset (Finset.subset_univ _) fun m _ hm => hf m fun a' ha' => hm ?_).symm
    exact Finset.mem_map.2 ⟨a', Finset.mem_univ _, ha'⟩
  have hpowC : ∀ n a a', (Cb ^ n) a a' = (Bbar ^ n) (σ a) (σ a') := by
    intro n
    induction n with
    | zero =>
      intro a a'
      rw [pow_zero, pow_zero, Matrix.one_apply, Matrix.one_apply]
      by_cases h : a = a'
      · subst h; simp
      · rw [if_neg h, if_neg (fun h' => h (hσinj h'))]
    | succ n ih =>
      intro a a'
      rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
      rw [hsum (fun m => Bbar (σ a) m * (Bbar ^ n) m (σ a')) fun m hm => by rw [hsupp a m hm, zero_mul]]
      refine Finset.sum_congr rfl fun a'' _ => ?_
      rw [ih]; rfl
  have hCnil : IsNilpotent Cb := ⟨N, by ext a a'; rw [hpowC, hBbarN]; rfl⟩
  let αt : Fin (S.blockLength l0) → IsLocalRing.ResidueField (c.stageRing S.extendedTower.numBlocks) := fun a' =>
    res ⟨_, H.xpow_neg_mul_alpha_mem hB (hσ a').1⟩
  have hCb : Cb = companion αt := by
    ext a a'
    show res ⟨linearPartCoeff S s0 M (σ a) (σ a'), _⟩ = _
    have hr : ¬ ((σ a : ℕ) < S.numRoots) := by have := (hσ a).1; omega
    have hr' := (hσ a').1
    have hbb : S.block (σ a) = S.block (σ a') := (hσ a).2.1.trans (hσ a').2.1.symm
    have hd := mv_sub_mv_eq_pos_sub_mul (s0 := s0) (M := M) (hσ a).1 hr'
    rw [(hσ a).2.2, (hσ a').2.2] at hd
    unfold companion
    rw [Matrix.of_apply]
    by_cases hlast : (a : ℕ) + 1 = S.blockLength l0
    · rw [if_pos hlast]
      have hne : ¬ S.blockPosition (σ a') = S.blockPosition (σ a) + 1 := by rw [(hσ a).2.2, (hσ a').2.2]; have := a'.2; omega
      have hB' : S.connectionMatrix (σ a) (σ a') = -S.connectionCoeff (σ a') := by
        unfold StrictHenselianSetting.connectionMatrix
        rw [if_pos ⟨(hσ a).1, hr', hbb⟩] at *
        rw [if_neg hne, if_pos (by rw [(hσ a).2.2, hqσ]; exact hlast)]
      have : (⟨linearPartCoeff S s0 M (σ a) (σ a'), H.linearPartCoeff_mem hB _ _⟩ : c.stageRing S.extendedTower.numBlocks) =
          -⟨_, H.xpow_neg_mul_alpha_mem hB (hσ a').1⟩ := by
        apply Subtype.ext
        show linearPartCoeff S s0 M (σ a) (σ a') = -(S.frame.valuePow (-(((S.blockLength (σ a') : ℝ) - S.blockPosition (σ a')) * s0)) * S.connectionCoeff (σ a'))
        unfold linearPartCoeff
        rw [if_neg hr, if_pos hr', hB', hd, hqσ, (hσ a').2.2]
        have : ((a' : ℝ) - a) * s0 - s0 = -(((S.blockLength l0 : ℝ) - a') * s0) := by
          have : (a : ℝ) + 1 = S.blockLength l0 := by exact_mod_cast hlast
          linear_combination (-s0) * this
        rw [this, mul_neg]
      rw [this, map_neg]
    · rw [if_neg hlast]
      by_cases hnext : (a' : ℕ) = a + 1
      · rw [if_pos hnext]
        have hB' : S.connectionMatrix (σ a) (σ a') = 1 := by
          unfold StrictHenselianSetting.connectionMatrix
          rw [if_pos ⟨(hσ a).1, hr', hbb⟩, if_pos (by rw [(hσ a).2.2, (hσ a').2.2]; exact hnext)]
        have : (⟨linearPartCoeff S s0 M (σ a) (σ a'), H.linearPartCoeff_mem hB _ _⟩ : c.stageRing S.extendedTower.numBlocks) = 1 := by
          apply Subtype.ext
          show linearPartCoeff S s0 M (σ a) (σ a') = 1
          unfold linearPartCoeff
          rw [if_neg hr, if_pos hr', hB', hd, mul_one]
          have : ((a' : ℝ) - a) * s0 - s0 = 0 := by
            have : (a' : ℝ) = a + 1 := by exact_mod_cast hnext
            rw [this]; ring
          rw [this, xpow_zero H.isStd]
        rw [this, map_one]
      · rw [if_neg hnext]
        have hB' : S.connectionMatrix (σ a) (σ a') = 0 := by
          unfold StrictHenselianSetting.connectionMatrix
          rw [if_pos ⟨(hσ a).1, hr', hbb⟩, if_neg (by rw [(hσ a).2.2, (hσ a').2.2]; exact hnext),
            if_neg (by rw [(hσ a).2.2, hqσ]; exact hlast)]
        have : (⟨linearPartCoeff S s0 M (σ a) (σ a'), H.linearPartCoeff_mem hB _ _⟩ : c.stageRing S.extendedTower.numBlocks) = 0 := by
          apply Subtype.ext
          show linearPartCoeff S s0 M (σ a) (σ a') = 0
          unfold linearPartCoeff
          rw [if_neg hr, if_pos hr', hB', mul_zero]
        rw [this, map_zero]
  rw [hCb, isNilpotent_companion_iff] at hCnil
  obtain ⟨a0, ha0⟩ := hσs l0 hl0 rfl
  have h0 := congrFun hCnil a0
  simp only [Pi.zero_apply, αt, res] at h0
  rw [IsLocalRing.residue_eq_zero_iff, H.mem_maximalIdeal_chartRing_iff] at h0
  simp only [ha0] at h0
  exact absurd hn (ne_of_lt h0)

theorem V0_isGoodDerivation_of_eq_minSlope (hB : S.NoNonzeroParamResidue) (hs : (s0 : EReal) = S.minSlope) :
    S.IsGoodDerivation (S.chartScaledHenselization c (S.scaleExponent s0 M)) (omegaLinearPart S Ch s0 M (S.liftedMonomial (-s0))) := by
  refine Or.inr fun N => ?_
  by_contra hcon
  push Not at hcon
  have small := H.norm_linearPartMatrix_pow_lt_one_of_iterate_mem_maxIdealSqSet hB hcon
  rcases minSlope_attained hs with ⟨i, hi, h0, hv⟩ | ⟨l0, hl0, h0, hv⟩
  · have h := small i i
    rw [H.linearPartMatrix_pow_apply_of_lt hi N i, if_pos rfl, norm_pow] at h
    have hn : ‖linearPartCoeff S s0 M i i‖ = 1 := by
      unfold linearPartCoeff; rw [if_pos hi, if_pos rfl, ← hv]
      exact norm_xpow_neg_addValReal_mul_eq_one H.isStd h0 (addValReal_mem_divisibleValueGroup' (derivParamLogResidue_mem_residueField H.isStd hi) h0)
    rw [hn, one_pow] at h; exact lt_irrefl _ h
  · have hpos : S.blockPosition l0 < S.blockLength l0 := (H.isStd.blockPosition_lt_and_injective_in_block hB l0 hl0).1
    have hq : ((S.blockLength l0 : ℝ) - S.blockPosition l0) ≠ 0 := by
      have : (S.blockPosition l0 : ℝ) < S.blockLength l0 := by exact_mod_cast hpos
      linarith
    have hv' : ((S.blockLength l0 : ℝ) - S.blockPosition l0) * s0 = addValReal (S.connectionCoeff l0) := by
      rw [← hv]; field_simp
    have hn : ‖S.frame.valuePow (-(((S.blockLength l0 : ℝ) - S.blockPosition l0) * s0)) * S.connectionCoeff l0‖ = 1 := by
      rw [hv']; exact norm_xpow_neg_addValReal_mul_eq_one H.isStd h0 (addValReal_mem_divisibleValueGroup' (H.isStd.connectionCoeff_mem l0) h0)
    obtain ⟨j, l, hjl⟩ := H.exists_linearPartMatrix_pow_entry_not_norm_lt_one hB hl0 hn N
    exact hjl (small j l)

end GoodnessData

end Foliation.Curves.LocalToGlobal
