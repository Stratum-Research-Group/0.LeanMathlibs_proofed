import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CompletionChartPropositions
import Desingularization.LogResolution.ValuationCharts.CenterSubalgebraMap
open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.CenterSubalgebraMonomials

universe u

theorem zpow_mem_of_inv_mem {Ω : Type u} [Field Ω] {κ : Subfield Ω} (S : Subalgebra κ Ω) {a : Ω} (ha : a ∈ S)
    (hai : a⁻¹ ∈ S) (n : ℤ) : a ^ n ∈ S := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]
    exact S.pow_mem ha m
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact S.pow_mem hai m

theorem isUnitTimesMonomial_of_isUnitMulLaurentMonomial {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {κ : Subfield Ω} {L : IntermediateField κ Ω}
    (S : Subalgebra κ Ω) (R : Subalgebra κ L) {n : ℕ} (x : Fin n → Ω) (x₀ : Fin n → R) (hx : ∀ i, x i ≠ 0)
    (hSunit : ∀ s ∈ S, w s = 1 → s⁻¹ ∈ S) (hSle : ∀ s ∈ S, w s ≤ 1)
    (hRL : ∀ f : Ω, f ∈ R.map L.val ↔ f ∈ L ∧ f ∈ S)
    (he : ∀ i, ∃ ε ∈ S, w ε = 1 ∧ ((x₀ i : L) : Ω) = x i * ε) (b : L) (hb : IsUnitMulLaurentMonomial (S : Set Ω) x b) :
    Desingularization.IsUnitTimesMonomial R x₀ b := by
  classical
  obtain ⟨g, hgS, hg0, hgi, a, hba⟩ := hb
  choose ε hεS hε1 hx₀ using he
  have hε0 : ∀ i, ε i ≠ 0 := fun i h => by
    have h1 := hε1 i
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have hx₀0 : ∀ i, ((x₀ i : L) : Ω) ≠ 0 := fun i => by
    rw [hx₀ i]
    exact mul_ne_zero (hx i) (hε0 i)
  have hg1 : w g = 1 := by
    apply le_antisymm (hSle g hgS)
    have h1 := hSle _ hgi
    rw [map_inv₀] at h1
    have hpos : 0 < w g := by
      rw [pos_iff_ne_zero]
      exact (map_ne_zero w).2 hg0
    exact (inv_le_one₀ hpos).1 h1
  set E : Ω := g * ∏ i, ε i ^ (-a i) with hE
  have hES : E ∈ S :=
    S.mul_mem hgS (S.prod_mem fun i _ => zpow_mem_of_inv_mem S (hεS i) (hSunit _ (hεS i) (hε1 i)) _)
  have hE0 : E ≠ 0 := mul_ne_zero hg0 (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hε0 i))
  have hEi : E⁻¹ ∈ S := by
    rw [hE, mul_inv, ← Finset.prod_inv_distrib]
    refine S.mul_mem hgi (S.prod_mem fun i _ => ?_)
    rw [← zpow_neg, neg_neg]
    exact zpow_mem_of_inv_mem S (hεS i) (hSunit _ (hεS i) (hε1 i)) _
  have hE1 : w E = 1 := by
    rw [hE, map_mul, hg1, one_mul, map_prod]
    exact Finset.prod_eq_one fun i _ => by rw [map_zpow₀, hε1 i, one_zpow]
  have hbE : (b : Ω) = E * ∏ i, ((x₀ i : L) : Ω) ^ a i := by
    rw [hba, hE]
    simp_rw [hx₀, mul_zpow]
    rw [Finset.prod_mul_distrib, mul_assoc, ← mul_assoc (∏ i, ε i ^ (-a i)), mul_comm (∏ i, ε i ^ (-a i)),
      mul_assoc, ← Finset.prod_mul_distrib]
    simp_rw [← zpow_add₀ (hε0 _), neg_add_cancel, zpow_zero, Finset.prod_const_one, mul_one]
  have hP0 : (∏ i, ((x₀ i : L) : Ω) ^ a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx₀0 i)
  have hPL : (∏ i, ((x₀ i : L) : Ω) ^ a i) ∈ L := by
    refine L.prod_mem fun i _ => ?_
    exact IntermediateField.pow_mem L (x₀ i : L).2 (a i)
  have hEL : E ∈ L := by
    have : E = (b : Ω) * (∏ i, ((x₀ i : L) : Ω) ^ a i)⁻¹ := by
      rw [hbE, mul_assoc, mul_inv_cancel₀ hP0, mul_one]
    rw [this]
    exact L.mul_mem b.2 (L.inv_mem hPL)
  have hEiL : E⁻¹ ∈ L := L.inv_mem hEL
  exact isUnitTimesMonomial_of_eq_mul_prod x₀ ((hRL E).2 ⟨hEL, hES⟩) hE1 ((hRL _).2 ⟨hEiL, hEi⟩) a b hbE

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion
