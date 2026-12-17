import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HahnFieldAutomorphisms
open Set

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
universe u

theorem hahnField_sphericallyComplete : HahnFieldSphericallyComplete.{u} := by
  intro κ _ S _ hS
  classical
  have hd : ∀ a ∈ S, ∀ b ∈ S, ‖a.1 - b.1‖ ≤ max a.2 b.2 := by
    intro a ha b hb
    obtain ⟨z, h1, h2⟩ := hS a ha b hb
    rw [mem_closedBall_iff_norm] at h2
    rw [mem_closedBall_iff_norm'] at h1
    exact (SphericallyComplete.norm_sub_le_max _ z _).trans (max_le_max h1 h2)
  let f : ℝ → κ := fun γ =>
    if h : ∃ a ∈ S, a.2 < Real.exp (-γ) then h.choose.1.coeff γ else 0
  have hf : ∀ a ∈ S, ∀ γ, a.2 < Real.exp (-γ) → f γ = a.1.coeff γ := by
    intro a ha γ hγ
    have h : ∃ a ∈ S, a.2 < Real.exp (-γ) := ⟨a, ha, hγ⟩
    have h1 := (hd _ h.choose_spec.1 a ha).trans_lt (max_lt h.choose_spec.2 hγ)
    have h2 := RealHahnSeriesField.norm_lt_exp_iff.1 h1 γ le_rfl
    rw [RealHahnSeriesField.coeff_sub, sub_eq_zero] at h2
    simp only [f, dif_pos h, h2]
  have hwf : (Function.support f).IsWF := by
    rw [Set.isWF_iff_no_descending_seq]
    intro u hu hmem
    have h0 : ∃ a ∈ S, a.2 < Real.exp (-u 0) := by
      by_contra h
      exact hmem 0 (dif_neg h)
    obtain ⟨a, ha, h0⟩ := h0
    refine Set.isWF_iff_no_descending_seq.1 a.1.isWF_support u hu fun n => ?_
    have := hf a ha (u n)
      (h0.trans_le (Real.exp_le_exp.2 (neg_le_neg (hu.antitone (Nat.zero_le n)))))
    rw [Function.mem_support, ← this]
    exact hmem n
  refine ⟨RealHahnSeriesField.mk f hwf, mem_iInter₂.2 fun b hb => ?_⟩
  rw [mem_closedBall_iff_norm]
  by_contra! h
  have hb0 : 0 ≤ b.2 := by simpa using hd b hb b hb
  have hne : RealHahnSeriesField.mk f hwf - b.1 ≠ 0 := norm_pos_iff.1 (hb0.trans_lt h)
  rw [RealHahnSeriesField.norm_of_ne_zero hne] at h
  apply RealHahnSeriesField.coeff_order_ne_zero hne
  rw [RealHahnSeriesField.coeff_sub, RealHahnSeriesField.coeff_mk, hf b hb _ h, sub_self]

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
