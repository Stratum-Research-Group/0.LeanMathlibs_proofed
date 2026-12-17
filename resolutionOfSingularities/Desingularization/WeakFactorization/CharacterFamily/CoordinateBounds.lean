import Desingularization.WeakFactorization.TorusChart.WeightedMonomialStage
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.ToricTowers

universe u

namespace Desingularization.WeakFactorization.CharacterFamily
open Desingularization.WeakFactorization.WeightedMonomials

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {X : ToricChart k K} {N : ℕ} {sg : ℤ} {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K}

private theorem coordShifted_twisted_eq (T : ToricChartData X N sg R D) (χ : Fin X.dim → ℤ) (w : ℤ)
    (i : Fin T.numCoords) :
    T.coordShifted i ((N : ℤ) • shiftedCharacter T χ w - w • T.weightMap) =
      parameterNumerator T χ w i % (N : ℤ) := by
  have hq : T.coordShifted i (quotientVector T χ w) = -(parameterNumerator T χ w i / (N : ℤ)) := by
    rw [quotientVector, map_add, map_sum, map_sum]
    simp only [map_zsmul, ToricBasis.coordShifted, T.dual, smul_eq_mul]
    simp
  rw [Int.emod_def, shiftedCharacter, map_sub, map_zsmul, map_zsmul, map_add, map_zsmul, hq]
  simp only [parameterNumerator, smul_eq_mul, map_sub, map_zsmul]
  ring

private theorem twisted_bounds (T : ToricChartData X N sg R D) (hN : 0 < N) (χ : Fin X.dim → ℤ) (w : ℤ)
    (i : Fin T.numCoords) :
    0 ≤ T.coordShifted i ((N : ℤ) • shiftedCharacter T χ w - w • T.weightMap) ∧
      T.coordShifted i ((N : ℤ) • shiftedCharacter T χ w - w • T.weightMap) < N := by
  rw [coordShifted_twisted_eq]
  exact ⟨Int.emod_nonneg _ (by exact_mod_cast hN.ne'), Int.emod_lt_of_pos _ (by exact_mod_cast hN)⟩

theorem twist_ideal_eq_span_monomial (T : ToricChartData X N sg R D) (hOK : GoodChart X) (hN : 0 < N) (hsg : sg = 1 ∨ sg = -1)
    (χ : Fin X.dim → ℤ) (hχ : X.weight χ = 1) (w : ℤ) :
    weightedSections (chartWeightIdeal X (sg * N)) N sg w R = _root_.Desingularization.LogRegularModels.spanIn R {X.monomial (shiftedCharacter T χ w)} := by
  rw [GoodChart] at hOK
  obtain ⟨-, hfrac, hgood⟩ := hOK
  obtain ⟨hreg, ⟨d, zz, -, hnon, hdim⟩, hunit, hexp⟩ := hgood N sg R D T
  
  have hcen : ∀ a ∈ X.center, a ∈ R := by
    intro a ha
    have hl := T.localized
    rw [_root_.Desingularization.LogRegularModels.spec] at hl
    obtain ⟨p, -, hRp⟩ := hl
    have hA : a ∈ X.adjoinMonomials T.exponentSet := by
      rw [ToricChart.adjoinMonomials]
      exact Algebra.subset_adjoin (Or.inl ha)
    have hloc : a ∈ _root_.Desingularization.LogRegularModels.localizationAt (X.adjoinMonomials T.exponentSet) p := by
      rw [_root_.Desingularization.LogRegularModels.localizationAt]
      exact Algebra.subset_adjoin (Or.inl hA)
    rwa [← hRp] at hloc
  have hfrac' : ∀ x : K, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x = a / b := by
    intro x
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x
    exact ⟨a, hcen a ha, b, hcen b hb, hb0, rfl⟩
  
  have hm0 : X.weight ((N : ℤ) • shiftedCharacter T χ w - w • T.weightMap) = 0 := weight_remainder T χ hχ w
  have hM : X.monomial (shiftedCharacter T χ w) ^ N * X.monomial (-(w • T.weightMap)) =
      X.monomial ((N : ℤ) • shiftedCharacter T χ w - w • T.weightMap) := by
    rw [← monomial_nsmul, ← monomial_add, sub_eq_add_neg, natCast_zsmul]
  have hmark := marked_shiftedCharacter T χ w
  rw [ToricBasis.Marked] at hmark
  have hu0 : ∀ j : T.UnitIndex, T.unitShifted j ((N : ℤ) • shiftedCharacter T χ w - w • T.weightMap) = 0 := by
    intro j
    rw [T.unit_exponent j _ hm0]
    simp [hmark j j.2, T.weightMap_finite j j.2]
  have hMR : X.monomial ((N : ℤ) • shiftedCharacter T χ w - w • T.weightMap) ∈ R := by
    refine (hexp _ hm0).2 ?_
    rw [ToricBasis.exponentSet]
    exact ⟨hm0, fun i => (twisted_bounds T hN χ w i).1, fun j => (hu0 j).ge⟩
  ext g
  rw [mem_weightedRing_iff T hsg w g, mem_spanIn_singleton]
  constructor
  · intro hg
    have hsne := monomial_ne_zero X (shiftedCharacter T χ w)
    have hwne := monomial_ne_zero X (-(w • T.weightMap))
    refine ⟨g / X.monomial (shiftedCharacter T χ w), ?_, by rw [div_mul_cancel₀ _ hsne]⟩
    have hu := hunit _ hm0
    rw [_root_.Desingularization.LogRegularModels.IsUnitIn] at hu
    obtain ⟨-, -, huinv⟩ := hu
    simp only [hu0, zpow_zero, Finset.prod_const_one, mul_one] at huinv
    have hP : ∏ i, T.coordinate i ^ (T.coordShifted i ((N : ℤ) • shiftedCharacter T χ w - w • T.weightMap)) =
        ∏ i, T.coordinate i ^ (T.coordShifted i ((N : ℤ) • shiftedCharacter T χ w - w • T.weightMap)).toNat := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← zpow_natCast, Int.toNat_of_nonneg (twisted_bounds T hN χ w i).1]
    have key : (g / X.monomial (shiftedCharacter T χ w)) ^ N *
        ∏ i, T.coordinate i ^ (T.coordShifted i ((N : ℤ) • shiftedCharacter T χ w - w • T.weightMap)).toNat ∈ R := by
      rw [← hP]
      have h1 := R.mul_mem hg huinv
      convert h1 using 1
      rw [inv_div, ← hM, div_pow]
      field_simp
    have hnon' : _root_.Desingularization.LogRegularModels.nonUnits R =
        _root_.Desingularization.LogRegularModels.spanIn R (Set.range (Sum.elim T.coordinate (Sum.elim T.unit zz))) := by
      rw [Set.Sum.elim_range, Set.Sum.elim_range, ← Set.union_assoc]
      exact hnon
    have hf : ∀ t, Sum.elim T.coordinate (Sum.elim T.unit zz) t ∈ R := by
      intro t
      have ht : Sum.elim T.coordinate (Sum.elim T.unit zz) t ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
        rw [hnon', _root_.Desingularization.LogRegularModels.spanIn]
        exact Submodule.subset_span ⟨t, rfl⟩
      rw [_root_.Desingularization.LogRegularModels.nonUnits] at ht
      exact ht.1
    have hdim' : ringKrullDim R = ((Fintype.card (Fin T.numCoords ⊕ (T.UnitIndex ⊕ Fin d)) : ℕ) : WithBot ℕ∞) := by
      rw [hdim]
      simp [Fintype.card_sum, add_assoc]
    exact key_integrality R hreg hfrac' (Sum.elim T.coordinate (Sum.elim T.unit zz)) hf hnon' hdim' Sum.inl
      Sum.inl_injective N hN (fun i => (T.coordShifted i ((N : ℤ) • shiftedCharacter T χ w - w • T.weightMap)).toNat)
      (fun i => by
        have hb := twisted_bounds T hN χ w i
        omega)
      _ key
  · rintro ⟨r, hr, rfl⟩
    rw [mul_pow, mul_assoc, hM]
    exact R.mul_mem (R.pow_mem hr N) hMR

theorem coordinate_bounds (T : ToricChartData X N sg R D) (hN : 0 < N) (χ : Fin X.dim → ℤ) (w : ℤ) (i : Fin T.numCoords) :
    0 ≤ T.coordShifted i ((N : ℤ) • shiftedCharacter T χ w - w • T.weightMap) ∧ T.coordShifted i ((N : ℤ) • shiftedCharacter T χ w - w • T.weightMap) < N := by
  exact twisted_bounds T hN χ w i

theorem rationalExponent_eq (T : ToricChartData X N sg R D) (χ : Fin X.dim → ℤ) (hχ : X.weight χ = 1) (w : ℤ) (i : Fin T.numCoords) :
    T.coordinateExponent i (shiftedCharacter T χ w) = (T.coordShifted i ((N : ℤ) • shiftedCharacter T χ w - w • T.weightMap) : ℚ) / N := by
  rw [ToricChartData.coordinateExponent, weight_shiftedCharacter T χ hχ w]

theorem rationalExponent_nonneg (T : ToricChartData X N sg R D) (hN : 0 < N) (χ : Fin X.dim → ℤ) (hχ : X.weight χ = 1) (w : ℤ)
    (i : Fin T.numCoords) : 0 ≤ T.coordinateExponent i (shiftedCharacter T χ w) := by
  rw [rationalExponent_eq T χ hχ w i]
  exact div_nonneg (by exact_mod_cast (coordinate_bounds T hN χ w i).1) (by positivity)

theorem rationalExponent_lt_one (T : ToricChartData X N sg R D) (hN : 0 < N) (χ : Fin X.dim → ℤ) (hχ : X.weight χ = 1) (w : ℤ)
    (i : Fin T.numCoords) : T.coordinateExponent i (shiftedCharacter T χ w) < 1 := by
  have hb := (coordinate_bounds T hN χ w i).2
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  rw [rationalExponent_eq T χ hχ w i, div_lt_one hNq]
  exact_mod_cast hb

end Desingularization.WeakFactorization.CharacterFamily
