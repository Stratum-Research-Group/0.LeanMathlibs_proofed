import Foliation.Curves.LocalToGlobal.LinearPartIterates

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

theorem linearPartMatrix_pow_apply_of_lt {i : Fin S.dim} (hi : (i : ℕ) < S.numRoots) (N : ℕ) (m : Fin S.dim) :
    (linearPartMatrix S s0 M ^ N) i m = if m = i then linearPartCoeff S s0 M i i ^ N else 0 := by
  classical
  induction N generalizing m with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases h : m = i
    · subst h; simp
    · rw [if_neg (Ne.symm h), if_neg h]
  | succ N ih =>
    rw [pow_succ', Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [ih m]; show linearPartCoeff S s0 M i i * _ = _; split_ifs <;> ring
    · intro l _ hl; show linearPartCoeff S s0 M i l * _ = 0
      unfold linearPartCoeff; rw [if_pos hi, if_neg hl, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h

theorem chartRing_norm_le_one {a : Ω} (ha : a ∈ c.stageRing S.extendedTower.numBlocks) : ‖a‖ ≤ 1 := (mem_Ka_and_norm_le_one_of_mem_R_J H.isStd H.c1L7 H.isChart ha).2

theorem chartRing_isLocalRing : IsLocalRing (c.stageRing S.extendedTower.numBlocks) := ((H.c1L7 S.extendedTower (isTower_T' H.isStd) c H.isChart).2 S.extendedTower.numBlocks le_rfl).2.2.2.2.1

theorem mem_maximalIdeal_chartRing_iff (a : c.stageRing S.extendedTower.numBlocks) :
    a ∈ @IsLocalRing.maximalIdeal _ _ H.chartRing_isLocalRing ↔ ‖(a : Ω)‖ < 1 := by
  have := H.chartRing_isLocalRing
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have hdom := (isDominatedHenselianSubring_R_J H.isStd H.c1L7 H.isChart).1
  constructor
  · intro hu
    rcases (H.chartRing_norm_le_one a.2).lt_or_eq with h | h
    · exact h
    · exact absurd (isUnit_iff_exists_inv.2 ⟨⟨(a : Ω)⁻¹, hdom.2 _ a.2 h⟩, Subtype.ext (by
        show (a : Ω) * (a : Ω)⁻¹ = 1
        exact mul_inv_cancel₀ (by intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h))⟩) hu
  · rintro hlt ⟨u, hu⟩
    have h1 : ((u : c.stageRing S.extendedTower.numBlocks) : Ω) * ((u⁻¹ : (c.stageRing S.extendedTower.numBlocks)ˣ) : c.stageRing S.extendedTower.numBlocks) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
    have hb := H.chartRing_norm_le_one ((u⁻¹ : (c.stageRing S.extendedTower.numBlocks)ˣ) : c.stageRing S.extendedTower.numBlocks).2
    have := congrArg norm h1
    rw [norm_mul, norm_one, hu] at this
    nlinarith [norm_nonneg ((((u⁻¹ : (c.stageRing S.extendedTower.numBlocks)ˣ) : c.stageRing S.extendedTower.numBlocks)) : Ω), norm_nonneg (a : Ω)]

end GoodnessData

theorem exists_block_enumeration (hS : S.IsStandard) (hB : S.NoNonzeroParamResidue) (l0 : Fin S.dim) :
    ∃ σ : Fin (S.blockLength l0) → Fin S.dim, (∀ a, S.numRoots ≤ (σ a : ℕ) ∧ S.block (σ a) = S.block l0 ∧ S.blockPosition (σ a) = a) ∧
      ∀ m : Fin S.dim, S.numRoots ≤ (m : ℕ) → S.block m = S.block l0 → ∃ a, σ a = m := by
  classical
  have hbl := hS.blockPosition_lt_and_injective_in_block hB
  set Bset := Finset.univ.filter (fun l : Fin S.dim => S.numRoots ≤ (l : ℕ) ∧ S.block l = S.block l0) with hBset
  have hq : S.blockLength l0 = Bset.card := rfl
  have hinj : Set.InjOn S.blockPosition Bset := by
    intro a ha b hb hab
    simp only [hBset, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
    exact (hbl a ha.1).2 b hb.1 (ha.2.trans hb.2.symm) hab
  have hsub : Bset.image S.blockPosition ⊆ Finset.range (S.blockLength l0) := by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hx
    simp only [hBset, Finset.mem_filter, Finset.mem_univ, true_and] at hl
    rw [Finset.mem_range, ← blockLength_eq_of_blk_eq hl.2]; exact (hbl l hl.1).1
  have heq : Bset.image S.blockPosition = Finset.range (S.blockLength l0) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range, Finset.card_image_of_injOn hinj, hq])
  have hex : ∀ a : Fin (S.blockLength l0), ∃ l ∈ Bset, S.blockPosition l = a := by
    intro a
    have : (a : ℕ) ∈ Bset.image S.blockPosition := by rw [heq]; exact Finset.mem_range.2 a.2
    exact Finset.mem_image.1 this
  choose σ hσB hσp using hex
  refine ⟨σ, fun a => ?_, fun m hm hmb => ?_⟩
  · have := hσB a
    simp only [hBset, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact ⟨this.1, this.2, hσp a⟩
  · have hmB : m ∈ Bset := by simp [hBset, hm, hmb]
    have hlt : S.blockPosition m < S.blockLength l0 := by rw [← blockLength_eq_of_blk_eq hmb]; exact (hbl m hm).1
    refine ⟨⟨S.blockPosition m, hlt⟩, hinj (hσB _) hmB ?_⟩
    rw [hσp]

end Foliation.Curves.LocalToGlobal
