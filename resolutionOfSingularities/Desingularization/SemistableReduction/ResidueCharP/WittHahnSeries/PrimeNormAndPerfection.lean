import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.TeichmullerNormDefs

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

theorem valuationSubringPerfect : ValuationSubringPerfect.{u} := by
  intro p _ κ _ _ _ 𝒪 a ha
  obtain ⟨b, hb⟩ := (PerfectRing.bijective_frobenius (R := κ) (p := p)).surjective a
  replace hb : b ^ p = a := hb
  refine ⟨b, ?_, hb⟩
  rcases 𝒪.mem_or_inv_mem b with h | h
  · exact h
  · by_cases hb0 : b = 0
    · rw [hb0]; exact 𝒪.zero_mem
    · have hp : p = (p - 1) + 1 := (Nat.succ_pred_eq_of_pos (Fact.out : p.Prime).pos).symm
      have : b = a * (b⁻¹) ^ (p - 1) := by
        rw [← hb]
        conv_rhs => rw [hp, pow_succ]
        simp only [Nat.add_sub_cancel]
        rw [inv_pow, mul_comm (b ^ (p - 1)) b, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hb0), mul_one]
      rw [this]
      exact mul_mem ha (pow_mem h _)

theorem mapPreservesOrderAndSingle : MapPreservesOrderAndSingle.{u} := by
  intro p e R R' _ _ f x
  refine ⟨fun g hg h hh => by rw [coeff_map, hg h hh, map_zero], fun g a => ?_⟩
  apply ext
  intro h
  rw [coeff_map]
  by_cases hh : h = g
  · subst hh; rw [coeff_single_same, coeff_single_same]
  · rw [coeff_single_of_ne hh, coeff_single_of_ne hh, map_zero]

theorem existsLimitOfCoeffStationary : ExistsLimitOfCoeffStationary.{u} := by
  intro p e R _ x hx
  choose N hN using hx
  have key : ∀ g h : ℝ, h < g → (x (N (h + 1))).coeff h = (x (N g)).coeff h := by
    intro g h hh
    have h1 := hN (h + 1) (N (h + 1)) le_rfl (max (N (h + 1)) (N g)) (le_max_left _ _) h (by linarith)
    have h2 := hN g (N g) le_rfl (max (N (h + 1)) (N g)) (le_max_right _ _) h hh
    rw [h1, h2]
  have hwf : (Function.support fun h : ℝ => (x (N (h + 1))).coeff h).IsWF := by
    rw [Set.isWF_iff_no_descending_seq]
    intro f hf hmem
    have h0 := (x (N (f 0 + 1))).isWF_support
    rw [Set.isWF_iff_no_descending_seq] at h0
    refine h0 f hf fun n => ?_
    have hle : f n ≤ f 0 := hf.antitone (Nat.zero_le n)
    have h3 := hmem n
    simp only [Function.mem_support] at h3
    change (x (N (f 0 + 1))).coeff (f n) ≠ 0
    rw [← key (f 0 + 1) (f n) (by linarith)]
    exact h3
  refine ⟨mk _ hwf, fun g => ⟨N g, fun n hn h hh => ?_⟩⟩
  rw [coeff_mk, key g h hh]
  exact hN g (N g) le_rfl n hn h hh

theorem normPrimeMulLt_of_normPrimeEqExpNeg (hp : TeichmullerNormProperties.NormPrimeEqExpNeg.{u}) : NormPrimeMulLt.{u} := by
  intro p _ e he κ _ _ _ _ x hx
  rw [norm_mul, hp p e he κ]
  have h1 : Real.exp (-e) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have h2 : 0 < ‖x‖ := norm_pos_iff.2 hx
  nlinarith

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
