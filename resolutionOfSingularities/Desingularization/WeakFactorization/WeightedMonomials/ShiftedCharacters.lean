import Desingularization.WeakFactorization.WeightedMonomials.Integrality
import Desingularization.WeakFactorization.ToricTowers.WallSideData
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.ToricTowers

universe u

namespace Desingularization.WeakFactorization.WeightedMonomials

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem monomial_add (X : ToricChart k K) (m m' : Fin X.dim → ℤ) : X.monomial (m + m') = X.monomial m * X.monomial m' := by
  simp only [ToricChart.monomial, ofAdd_add, map_mul, Units.val_mul]

theorem monomial_zero (X : ToricChart k K) : X.monomial 0 = 1 := by
  simp only [ToricChart.monomial, ofAdd_zero, map_one, Units.val_one]

theorem monomial_ne_zero (X : ToricChart k K) (m : Fin X.dim → ℤ) : X.monomial m ≠ 0 := by
  exact Units.ne_zero _

theorem monomial_nsmul (X : ToricChart k K) (n : ℕ) (m : Fin X.dim → ℤ) : X.monomial (n • m) = X.monomial m ^ n := by
  simp only [ToricChart.monomial, ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val]

theorem monomial_neg (X : ToricChart k K) (m : Fin X.dim → ℤ) : X.monomial (-m) = (X.monomial m)⁻¹ := by
  simp only [ToricChart.monomial, ofAdd_neg, map_inv, Units.val_inv_eq_inv_val]

theorem mem_spanIn_singleton (R : Subalgebra k K) (a x : K) :
    x ∈ _root_.Desingularization.LogRegularModels.spanIn R {a} ↔ ∃ r ∈ R, x = r * a := by
  show x ∈ (Submodule.span R {a} : Set K) ↔ _
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r, r.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

theorem power_spanIn_singleton (R : Subalgebra k K) (t : K) (n : ℕ) :
    (∀ f ∈ productsOfLength (_root_.Desingularization.LogRegularModels.spanIn R {t}) n, ∃ r ∈ R, f = r * t ^ n) ∧ t ^ n ∈ productsOfLength (_root_.Desingularization.LogRegularModels.spanIn R {t}) n := by
  refine ⟨?_, ?_⟩
  · rintro f ⟨l, hl, rfl⟩
    have h : ∀ i, ∃ r ∈ R, l i = r * t := fun i => (mem_spanIn_singleton R t (l i)).1 (hl i)
    choose r hr hrl using h
    refine ⟨∏ i, r i, prod_mem fun i _ => hr i, ?_⟩
    rw [Finset.prod_congr rfl fun i _ => hrl i, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  · refine ⟨fun _ => t, fun _ => (mem_spanIn_singleton R t t).2 ⟨1, R.one_mem, (one_mul t).symm⟩, ?_⟩
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem mem_span_power_spanIn_singleton_iff (R : Subalgebra k K) (t x : K) (n : ℕ) :
    x ∈ _root_.Desingularization.LogRegularModels.spanIn R (productsOfLength (_root_.Desingularization.LogRegularModels.spanIn R {t}) n) ↔ x ∈ _root_.Desingularization.LogRegularModels.spanIn R {t ^ n} := by
  obtain ⟨h1, h2⟩ := power_spanIn_singleton R t n
  have key : Submodule.span R (productsOfLength (_root_.Desingularization.LogRegularModels.spanIn R {t}) n) = Submodule.span R {t ^ n} := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro f hf
      obtain ⟨r, hr, rfl⟩ := h1 f hf
      exact (mem_spanIn_singleton R (t ^ n) _).2 ⟨r, hr, rfl⟩
    · exact Submodule.span_mono (Set.singleton_subset_iff.mpr h2)
  change x ∈ ((Submodule.span R (productsOfLength (_root_.Desingularization.LogRegularModels.spanIn R {t}) n) : Submodule R K) : Set K) ↔
    x ∈ ((Submodule.span R {t ^ n} : Submodule R K) : Set K)
  rw [key]

theorem monomial_sign_pow (X : ToricChart k K) (κ : Fin X.dim → ℤ) (sg s : ℤ) (hsg : sg = 1 ∨ sg = -1) (n : ℕ)
    (hn : (n : ℤ) = sg * s) : X.monomial (sg • κ) ^ n = X.monomial (s • κ) := by
  rw [← monomial_nsmul]
  congr 1
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, hn]
  rcases hsg with rfl | rfl <;> ring

theorem mem_weightedRing_iff {X : ToricChart k K} {N : ℕ} {sg : ℤ} {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : ToricChartData X N sg R D)
    (hsg : sg = 1 ∨ sg = -1) (w : ℤ) (g : K) :
    g ∈ weightedSections (chartWeightIdeal X (sg * N)) N sg w R ↔ g ^ N * X.monomial (-(w • T.weightMap)) ∈ R := by
  have hA : chartWeightIdeal X (sg * N) R = _root_.Desingularization.LogRegularModels.spanIn R {X.monomial (sg • T.weightMap)} := T.unit_eq
  simp only [weightedSections, Set.mem_ofPred_eq]
  rw [hA]
  rcases le_or_gt 0 (sg * w) with hw | hw
  · have hn : ((sg * w).toNat : ℤ) = sg * w := Int.toNat_of_nonneg hw
    have hpow : X.monomial (sg • T.weightMap) ^ (sg * w).toNat = X.monomial (w • T.weightMap) :=
      monomial_sign_pow X T.weightMap sg w hsg _ hn
    have hne : X.monomial (w • T.weightMap) ≠ 0 := monomial_ne_zero X _
    rw [monomial_neg]
    constructor
    · rintro ⟨hpos, -⟩
      have h := hpos hw
      rw [mem_span_power_spanIn_singleton_iff, hpow, mem_spanIn_singleton] at h
      obtain ⟨r, hr, h⟩ := h
      rw [h, mul_assoc, mul_inv_cancel₀ hne, mul_one]
      exact hr
    · intro h
      refine ⟨fun _ => ?_, fun hneg => absurd hneg (not_lt.mpr hw)⟩
      rw [mem_span_power_spanIn_singleton_iff, hpow, mem_spanIn_singleton]
      exact ⟨_, h, by rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]⟩
  · have hn : ((-(sg * w)).toNat : ℤ) = sg * (-w) := by
      rw [Int.toNat_of_nonneg (neg_nonneg.mpr hw.le)]
      ring
    have hpow : X.monomial (sg • T.weightMap) ^ (-(sg * w)).toNat = X.monomial (-(w • T.weightMap)) := by
      rw [monomial_sign_pow X T.weightMap sg (-w) hsg _ hn, neg_smul]
    obtain ⟨h1, h2⟩ := power_spanIn_singleton R (X.monomial (sg • T.weightMap)) (-(sg * w)).toNat
    constructor
    · rintro ⟨-, hneg⟩
      have h := hneg hw _ h2
      rwa [hpow] at h
    · intro h
      refine ⟨fun hpos => absurd hw (not_lt.mpr hpos), fun _ f hf => ?_⟩
      obtain ⟨r, hr, rfl⟩ := h1 f hf
      rw [hpow]
      have e : g ^ N * (r * X.monomial (-(w • T.weightMap))) = r * (g ^ N * X.monomial (-(w • T.weightMap))) := by
        ring
      rw [e]
      exact R.mul_mem hr h

end Desingularization.WeakFactorization.WeightedMonomials

open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.ToricTowers

namespace Desingularization.WeakFactorization.WeightedMonomials

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {X : ToricChart k K} {N : ℕ} {sg : ℤ} {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K}

def parameterNumerator (T : ToricChartData X N sg R D) (χ : Fin X.dim → ℤ) (w : ℤ) (i : Fin T.numCoords) : ℤ :=
  w * T.coordShifted i ((N : ℤ) • χ - T.weightMap)

def quotientVector (T : ToricChartData X N sg R D) (χ : Fin X.dim → ℤ) (w : ℤ) : Fin X.dim → ℤ :=
  ∑ i : Fin T.numCoords, (-(parameterNumerator T χ w i / N)) • T.exponentVectors (.inl i) + ∑ j : T.UnitIndex, (-(w * χ j)) • T.exponentVectors (.inr (.inl j))

def shiftedCharacter (T : ToricChartData X N sg R D) (χ : Fin X.dim → ℤ) (w : ℤ) : Fin X.dim → ℤ := w • χ + quotientVector T χ w

theorem weight_quotientVector (T : ToricChartData X N sg R D) (χ : Fin X.dim → ℤ) (w : ℤ) : X.weight (quotientVector T χ w) = 0 := by
  have hm : ∀ t, X.weightHom (T.exponentVectors t) = 0 := T.mem_maximal
  simp only [quotientVector, ToricChart.weight, map_add, map_sum, map_zsmul, hm, smul_zero,
    Finset.sum_const_zero, add_zero]

theorem weight_shiftedCharacter (T : ToricChartData X N sg R D) (χ : Fin X.dim → ℤ) (hχ : X.weight χ = 1) (w : ℤ) : X.weight (shiftedCharacter T χ w) = w := by
  have hq : X.weightHom (quotientVector T χ w) = 0 := weight_quotientVector T χ w
  have h1 : X.weightHom χ = 1 := hχ
  simp only [shiftedCharacter, ToricChart.weight, map_add, map_zsmul, h1, hq, smul_eq_mul, mul_one, add_zero]

theorem coefficient_quotientVector_parameter (T : ToricChartData X N sg R D) (χ : Fin X.dim → ℤ) (w : ℤ) (i : Fin T.numCoords) :
    T.coefficients (.inl i) (quotientVector T χ w) = -(parameterNumerator T χ w i / N) := by
  simp only [quotientVector, map_add, map_sum, map_zsmul, T.dual, smul_eq_mul]
  simp

theorem coefficient_quotientVector_unit (T : ToricChartData X N sg R D) (χ : Fin X.dim → ℤ) (w : ℤ) (j : T.UnitIndex) :
    T.coefficients (.inr (.inl j)) (quotientVector T χ w) = -(w * χ j) := by
  simp only [quotientVector, map_add, map_sum, map_zsmul, T.dual, smul_eq_mul]
  simp

theorem marked_shiftedCharacter (T : ToricChartData X N sg R D) (χ : Fin X.dim → ℤ) (w : ℤ) : T.Marked (shiftedCharacter T χ w) := by
  intro j hj
  have h0 : T.coefficients (.inr (.inl ⟨j, hj⟩)) (quotientVector T χ w) = quotientVector T χ w j :=
    T.unit_exponent ⟨j, hj⟩ (quotientVector T χ w) (weight_quotientVector T χ w)
  have h1 : T.coefficients (.inr (.inl ⟨j, hj⟩)) (quotientVector T χ w) = -(w * χ j) :=
    coefficient_quotientVector_unit T χ w ⟨j, hj⟩
  simp only [shiftedCharacter, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← h0, h1]
  ring

theorem remainder_eq (T : ToricChartData X N sg R D) (χ : Fin X.dim → ℤ) (w : ℤ) :
    (N : ℤ) • shiftedCharacter T χ w - w • T.weightMap = w • ((N : ℤ) • χ - T.weightMap) + (N : ℤ) • quotientVector T χ w := by
  funext i
  simp only [shiftedCharacter, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem weight_remainder (T : ToricChartData X N sg R D) (χ : Fin X.dim → ℤ) (hχ : X.weight χ = 1) (w : ℤ) :
    X.weight ((N : ℤ) • shiftedCharacter T χ w - w • T.weightMap) = 0 := by
  have h1 : X.weightHom (shiftedCharacter T χ w) = w := weight_shiftedCharacter T χ hχ w
  have h2 : X.weightHom T.weightMap = N := T.weightMap_spec
  simp only [ToricChart.weight, map_sub, map_zsmul, h1, h2, smul_eq_mul]
  ring

theorem parameterExponent_remainder (T : ToricChartData X N sg R D) (χ : Fin X.dim → ℤ) (w : ℤ) (i : Fin T.numCoords) :
    T.coordShifted i ((N : ℤ) • shiftedCharacter T χ w - w • T.weightMap) = parameterNumerator T χ w i % N := by
  rw [remainder_eq]
  have hc : T.coordShifted i (quotientVector T χ w) = -(parameterNumerator T χ w i / N) :=
    coefficient_quotientVector_parameter T χ w i
  have hp : w * T.coordShifted i ((N : ℤ) • χ - T.weightMap) = parameterNumerator T χ w i := rfl
  rw [map_add, map_zsmul, map_zsmul, hc, smul_eq_mul, smul_eq_mul, hp]
  rw [Int.emod_def]
  ring

theorem unitExponent_remainder (T : ToricChartData X N sg R D) (χ : Fin X.dim → ℤ) (hχ : X.weight χ = 1) (w : ℤ) (j : T.UnitIndex) :
    T.unitShifted j ((N : ℤ) • shiftedCharacter T χ w - w • T.weightMap) = 0 := by
  rw [T.unit_exponent j _ (weight_remainder T χ hχ w)]
  have h1 : shiftedCharacter T χ w j = 0 := marked_shiftedCharacter T χ w j.1 j.2
  have h2 : T.weightMap j = 0 := T.weightMap_finite j.1 j.2
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1, h2, mul_zero, sub_zero]

end Desingularization.WeakFactorization.WeightedMonomials
