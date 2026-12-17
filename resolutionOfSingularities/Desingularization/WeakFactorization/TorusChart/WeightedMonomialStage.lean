import Desingularization.WeakFactorization.WeightedMonomials.ShiftedCharacters
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.ToricTowers

universe u

namespace Desingularization.WeakFactorization.WeightedMonomials

private theorem center_mem_of_localized {k K : Type u} [Field k] [Field K] [Algebra k K] {X : ToricChart k K} {N : ℕ} {sg : ℤ}
    {R : Subalgebra k K} {D : Desingularization.LogRegularModels.IdealSheaf k K} (T : ToricChartData X N sg R D) {x : K}
    (hx : x ∈ X.center) : x ∈ R := by
  have h := T.localized
  simp only [Desingularization.LogRegularModels.spec, ToricChart.adjoinMonomials] at h
  obtain ⟨p, -, hR⟩ := h
  rw [hR]
  simp only [Desingularization.LogRegularModels.localizationAt]
  exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inl hx)))

theorem weighted_monomial_stage (k : Type u) [Field k] [PerfectField k] : Desingularization.WeakFactorization.ToricTowers.WeightedMonomial k := by
  unfold Desingularization.WeakFactorization.ToricTowers.WeightedMonomial
  intro K _ _ X N sg R D T hX hN hsg w
  obtain ⟨χ, hχ⟩ := hX.1
  obtain ⟨hreg, ⟨d, zz, hzz, hnon, hdim⟩, hunit, hmono⟩ := hX.2.2 N sg R D T
  refine ⟨shiftedCharacter T χ w, weight_shiftedCharacter T χ hχ w, marked_shiftedCharacter T χ w, ?_⟩
  have hN0 : (0 : ℤ) < N := by exact_mod_cast hN
  have hm0 := weight_remainder T χ hχ w
  have hcoord := parameterExponent_remainder T χ w
  have hunit0 := unitExponent_remainder T χ hχ w
  have hcnn : ∀ i, 0 ≤ T.coordShifted i ((N : ℤ) • shiftedCharacter T χ w - w • T.weightMap) := fun i => by
    rw [hcoord]; exact Int.emod_nonneg _ hN0.ne'
  have hmR : X.monomial ((N : ℤ) • shiftedCharacter T χ w - w • T.weightMap) ∈ R := by
    rw [hmono _ hm0]
    exact ⟨hm0, hcnn, fun j => by rw [hunit0 j]⟩
  have hc0 := monomial_ne_zero X (shiftedCharacter T χ w)
  have key : ∀ g : K, g ^ N * X.monomial (-(w • T.weightMap)) =
      (g * (X.monomial (shiftedCharacter T χ w))⁻¹) ^ N *
        X.monomial ((N : ℤ) • shiftedCharacter T χ w - w • T.weightMap) := by
    intro g
    rw [sub_eq_add_neg, monomial_add, natCast_zsmul, monomial_nsmul, mul_pow, inv_pow]
    have : X.monomial (shiftedCharacter T χ w) ^ N ≠ 0 := pow_ne_zero N hc0
    field_simp
  ext g
  rw [mem_weightedRing_iff T hsg, mem_spanIn_singleton, key g]
  constructor
  · intro h
    refine ⟨g * (X.monomial (shiftedCharacter T χ w))⁻¹, ?_, (inv_mul_cancel_right₀ hc0 g).symm⟩
    set h' := g * (X.monomial (shiftedCharacter T χ w))⁻¹
    set m := (N : ℤ) • shiftedCharacter T χ w - w • T.weightMap
    let e : Fin T.numCoords → ℕ := fun i => (T.coordShifted i m).toNat
    have hP : (∏ i, T.coordinate i ^ T.coordShifted i m) * ∏ j, T.unit j ^ T.unitShifted j m =
        ∏ i, T.coordinate i ^ e i := by
      simp only [hunit0, zpow_zero, Finset.prod_const_one, mul_one]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← zpow_natCast, Int.toNat_of_nonneg (hcnn i)]
    have hu := hunit m hm0
    rw [hP] at hu
    obtain ⟨huR, hu0, huinv⟩ := hu
    have hPne : (∏ i, T.coordinate i ^ e i) ≠ 0 := by
      intro h0; rw [h0, div_zero] at hu0; exact hu0 rfl
    have hPeq : ∏ i, T.coordinate i ^ e i = X.monomial m * (X.monomial m / ∏ i, T.coordinate i ^ e i)⁻¹ := by
      rw [inv_div, mul_div_cancel₀ _ (monomial_ne_zero X m)]
    have hmem : h' ^ N * ∏ i, T.coordinate i ^ e i ∈ R := by
      rw [hPeq, ← mul_assoc]; exact R.mul_mem h huinv
    let f : Fin T.numCoords ⊕ (↥T.UnitIndex ⊕ Fin d) → K := Sum.elim T.coordinate (Sum.elim T.unit zz)
    have hrange : Set.range f = Set.range T.coordinate ∪ Set.range T.unit ∪ Set.range zz := by
      simp only [f, Set.Sum.elim_range, Set.union_assoc]
    have hnon' : Desingularization.LogRegularModels.nonUnits R =
        Desingularization.LogRegularModels.spanIn R (Set.range f) := by rw [hrange]; exact hnon
    have hfR : ∀ t, f t ∈ R := fun t => by
      have : f t ∈ Desingularization.LogRegularModels.nonUnits R := by
        rw [hnon']; exact Submodule.subset_span ⟨t, rfl⟩
      exact this.1
    have hdim' : ringKrullDim ↥R = ↑(Fintype.card (Fin T.numCoords ⊕ (↥T.UnitIndex ⊕ Fin d))) := by
      rw [hdim]; simp [Fintype.card_sum, add_assoc]
    have hfrac : ∀ x : K, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x = a / b := by
      intro x
      obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hX.2.1 x
      exact ⟨a, center_mem_of_localized T ha, b, center_mem_of_localized T hb, hb0, rfl⟩
    have he : ∀ i, e i < N := fun i => by
      have h1 := Int.toNat_of_nonneg (hcnn i)
      have h2 : T.coordShifted i m < N := by rw [hcoord]; exact Int.emod_lt_of_pos _ hN0
      show (T.coordShifted i m).toNat < N
      omega
    exact key_integrality R hreg hfrac f hfR hnon' hdim' (a := T.numCoords) Sum.inl Sum.inl_injective N hN e he h' hmem
  · rintro ⟨r, hr, rfl⟩
    rw [mul_inv_cancel_right₀ hc0]
    exact R.mul_mem (R.pow_mem hr N) hmR

end Desingularization.WeakFactorization.WeightedMonomials

namespace Desingularization.WeakFactorization.TorusChart

theorem weighted_monomial_stage (k : Type u) [Field k] [PerfectField k] : Desingularization.WeakFactorization.ToricTowers.WeightedMonomial k := by
  exact Desingularization.WeakFactorization.WeightedMonomials.weighted_monomial_stage k

end Desingularization.WeakFactorization.TorusChart
