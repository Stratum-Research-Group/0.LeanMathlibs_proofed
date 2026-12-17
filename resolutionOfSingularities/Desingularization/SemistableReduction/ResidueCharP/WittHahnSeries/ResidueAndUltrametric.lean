import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.TeichmullerNormDefs

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

theorem isUltrametricDistOfField_of_orderLeadingCoeffMulAdd (h3 : OrderLeadingCoeffMulAddOfIsDomain.{u}) : IsUltrametricDistOfField.{u} := by
  intro p _ e he κ _ _ _ _
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ?_
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  by_cases hxy : x + y = 0
  · rw [hxy, norm_zero]
    exact le_max_of_le_left (norm_nonneg _)
  have h := (h3 p e he κ x y hx hy).2.2.2.1 hxy
  rw [NormedFieldModel.norm_def (x + y), NormedFieldModel.norm_def x, NormedFieldModel.norm_def y, if_neg hx, if_neg hy,
    if_neg hxy]
  rcases min_le_iff.1 h with h | h
  · exact le_max_of_le_left (Real.exp_le_exp.2 (neg_le_neg h))
  · exact le_max_of_le_right (Real.exp_le_exp.2 (neg_le_neg h))

theorem residueCoeffZeroRingHom_of_coeffAddMul (hc : ZeroAndOneEqSingle.{u}) (ha : CoeffAddOfCoeffZeroBelow.{u}) (hm : CoeffMulOfCoeffZeroBelow.{u})
    (h1 : TeichmullerNormProperties.NormLeOneIff.{u})
    (h2 : TeichmullerNormProperties.NormLtOneIff.{u}) : ResidueCoeffZeroRingHom.{u} := by
  intro p _ e he κ _ _ _ _
  refine ⟨fun x y hx hy => ?_, fun x hx => ?_, ?_, fun a => coeff_teichmuller_zero a⟩
  · have hx' := (h1 p e he κ x).1 hx
    have hy' := (h1 p e he κ y).1 hy
    refine ⟨(ha p e he κ x y 0 hx' hy').2, ?_⟩
    have := (hm p e he κ x y 0 0 hx' hy').2
    rwa [add_zero] at this
  · rw [h2 p e he κ x]
    have hx' := (h1 p e he κ x).1 hx
    exact ⟨fun h0 h hh => (lt_or_eq_of_le hh).elim (hx' h) (fun h' => h' ▸ h0),
      fun h => h 0 le_rfl⟩
  · rw [(hc p e he κ).2]
    exact coeff_single_same 0 1

theorem sphericallyCompleteOfField_of_normSubLeIffTruncEq (hu : IsUltrametricDistOfField.{u}) (ht : NormSubLeIffTruncEq.{u}) : SphericallyCompleteOfField.{u} := by
  intro p _ e he κ _ _ _ _ S _ hS
  classical
  have := hu p e he κ
  have hd : ∀ a ∈ S, ∀ b ∈ S, ‖a.1 - b.1‖ ≤ max a.2 b.2 := by
    intro a ha b hb
    obtain ⟨z, h1, h2⟩ := hS a ha b hb
    rw [Metric.mem_closedBall] at h2
    rw [Metric.mem_closedBall'] at h1
    rw [← dist_eq_norm]
    exact (dist_triangle_max _ z _).trans (max_le_max h1 h2)
  let f : ℝ → κ := fun γ =>
    if h : ∃ a ∈ S, a.2 < Real.exp (-γ) then h.choose.1.coeff γ else 0
  have hf : ∀ a ∈ S, ∀ γ, a.2 < Real.exp (-γ) → f γ = a.1.coeff γ := by
    intro a ha γ hγ
    have h : ∃ a ∈ S, a.2 < Real.exp (-γ) := ⟨a, ha, hγ⟩
    have h1 := (hd _ h.choose_spec.1 a ha).trans_lt (max_lt h.choose_spec.2 hγ)
    have h2 := (ht p e he κ _ _ γ).2.2.1 h1 γ le_rfl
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
    change a.1.coeff (u n) ≠ 0
    rw [← this]
    exact hmem n
  refine ⟨mk f hwf, Set.mem_iInter₂.2 fun b hb => ?_⟩
  rw [mem_closedBall_iff_norm]
  by_contra! h
  have hb0 : 0 ≤ b.2 := by simpa using hd b hb b hb
  have hne : mk f hwf - b.1 ≠ 0 := norm_pos_iff.1 (hb0.trans_lt h)
  have hn : ‖mk f hwf - b.1‖ = Real.exp (-(mk f hwf - b.1).order) := by
    rw [NormedFieldModel.norm_def, if_neg hne]
  have hlt := (ht p e he κ (mk f hwf) b.1 (mk f hwf - b.1).order).2.2.2 fun g hg => by
    rw [coeff_mk]
    exact hf b hb g ((h.trans_eq hn).trans_le (Real.exp_le_exp.2 (neg_le_neg hg)))
  exact absurd hlt (by rw [← hn]; exact lt_irrefl _)

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
