import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.ConstantAddition

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

theorem teichmuller_neg_one (h : ZeroAndOneEqSingle.{u}) (hs : SingleMulSingle.{u}) (ha : CoeffAddOfCoeffZeroBelow.{u}) (hm : CoeffMulOfCoeffZeroBelow.{u}) (hc : TeichmullerNormProperties.TeichmullerAddModHigher.{u})
    (p : ℕ) [Fact p.Prime] (e : ℝ) (he : 0 < e) (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p] [RingModel p e R] (hp2 : p ≠ 2) :
    (teichmuller (-1) : TeichmullerSeries p e R) = -1 := by
  have hC1 : (teichmuller 1 : TeichmullerSeries p e R) = 1 := (h p e he R).2.symm
  have hC0 : (teichmuller 0 : TeichmullerSeries p e R) = 0 := C_zero h p e he R
  have hu : (teichmuller (-1) : TeichmullerSeries p e R) * teichmuller (-1) = 1 := by
    rw [← (C_mul_of_singleMulSingle h hs p e he R).1, neg_mul_neg, one_mul, hC1]
  obtain ⟨z, hz⟩ : ∃ z : TeichmullerSeries p e R, z = teichmuller (-1) + 1 := ⟨_, rfl⟩
  have hzz : z * z = 2 * z := by rw [hz]; linear_combination hu
  have hze : ∀ k < e, z.coeff k = 0 := by
    have h1 := (hc p e he R (-1) 1).1
    rw [neg_add_cancel, hC0, sub_zero, hC1] at h1
    rw [hz]; exact h1
  have hz0 : z = 0 := by
    by_contra hne
    have hg : e ≤ z.order := (leOrdIff_of_zeroAndOneEqSingle h p e he R z e hne).2 hze
    have hpos : 0 < z.order := lt_of_lt_of_le he hg
    have hb : ∀ k < z.order, z.coeff k = 0 := fun k hk => coeff_eq_zero_of_lt_order hk
    have h1 : (z * z).coeff z.order = 0 := (hm p e he R z z z.order z.order hb hb).1 _ (by linarith)
    have h2 : (∀ k < 0, (2 : TeichmullerSeries p e R).coeff k = 0) ∧ (2 : TeichmullerSeries p e R).coeff 0 = (2 : R) := by
      exact_mod_cast coeff_natCast_of_coeffAddOfCoeffZeroBelow p e he R h ha 2
    have h3 := (hm p e he R 2 z 0 z.order h2.1 hb).2
    rw [zero_add, h2.2, ← hzz, h1] at h3
    obtain ⟨m, hm'⟩ := (Fact.out : p.Prime).odd_of_ne_two hp2
    have hpR : ((2 * m + 1 : ℕ) : R) = 0 := by rw [← hm']; exact CharP.cast_eq_zero R p
    push_cast at hpR
    have h4 : z.coeff z.order = 0 := by linear_combination (z.coeff z.order) * hpR - (m : R) * h3.symm
    exact coeffOrderNeZero_of_zeroAndOneEqSingle h p e he R z hne h4
  rw [hz] at hz0
  exact eq_neg_of_add_eq_zero_left hz0

theorem coeffNegOfCoeffZeroBelow_of_singleMulSingle (h : ZeroAndOneEqSingle.{u}) (hd : CoeffSubOfCoeffEqBelow.{u}) (hs : SingleMulSingle.{u}) (hsc : CoeffSingleMul.{u}) (ha : CoeffAddOfCoeffZeroBelow.{u})
    (hm : CoeffMulOfCoeffZeroBelow.{u}) (hc : TeichmullerNormProperties.TeichmullerAddModHigher.{u}) : TeichmullerNormProperties.CoeffNegOfCoeffZeroBelow.{u} :=
  fun p _ e he R _ _ _ _ x => ⟨fun g H => coeff_neg_of_coeff_eq_zero_of_lt p e he R h hd x g H, fun hp2 g => by
    have h1 : -x = single 0 (-1) * x := by
      have h0 : (single 0 (-1) : TeichmullerSeries p e R) = -1 := teichmuller_neg_one h hs ha hm hc p e he R hp2
      rw [h0, neg_one_mul]
    have h2 := hsc p e he R 0 g (-1) x
    rw [zero_add] at h2
    rw [h1, h2, neg_one_mul]⟩

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
