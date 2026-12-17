import Desingularization.WeakFactorization.ToricTowers.WallSideData
import Desingularization.SemistableReduction.LogChartAlgebra.SncRegularityResidue
import Desingularization.WeakFactorization.RegularSystemOfParameters.PrimeSpans
import Desingularization.Statements
import Desingularization.LogResolution.MonomialFactorization.MonomialFactorizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open IsLocalRing

namespace Desingularization.WeakFactorization.ToricChartMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.ToricTowers Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable (X : ToricChart k K)

theorem monomial_add (a b : Fin X.dim → ℤ) : X.monomial (a + b) = X.monomial a * X.monomial b := by
  simp only [ToricChart.monomial, ofAdd_add, map_mul, Units.val_mul]

theorem monomial_zero : X.monomial 0 = 1 := by
  simp only [ToricChart.monomial, ofAdd_zero, map_one, Units.val_one]

theorem monomial_ne_zero (a : Fin X.dim → ℤ) : X.monomial a ≠ 0 := by
  exact Units.ne_zero _

theorem monomial_sub (a b : Fin X.dim → ℤ) : X.monomial (a - b) = X.monomial a / X.monomial b := by
  simp only [ToricChart.monomial, ofAdd_sub, map_div, Units.val_div_eq_div_val]

theorem monomial_neg (a : Fin X.dim → ℤ) : X.monomial (-a) = (X.monomial a)⁻¹ := by
  simp only [ToricChart.monomial, ofAdd_neg, map_inv, Units.val_inv_eq_inv_val]

theorem weight_add (a b : Fin X.dim → ℤ) : X.weight (a + b) = X.weight a + X.weight b := by
  simp only [ToricChart.weight, map_add]
theorem weight_sub (a b : Fin X.dim → ℤ) : X.weight (a - b) = X.weight a - X.weight b := by
  simp only [ToricChart.weight, map_sub]
theorem weight_neg (a : Fin X.dim → ℤ) : X.weight (-a) = - X.weight a := by
  simp only [ToricChart.weight, map_neg]

end

section
variable {X : ToricChart k K} {N : ℕ} {sg : ℤ} {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : ToricChartData X N sg R D)

theorem parameterExponent_basisVector (i : Fin T.numCoords) (t : Fin T.numCoords ⊕ T.UnitIndex ⊕ Fin T.numExtra) :
    T.coordShifted i (T.exponentVectors t) = if (.inl i : Fin T.numCoords ⊕ T.UnitIndex ⊕ Fin T.numExtra) = t then 1 else 0 := by
  exact T.dual (.inl i) t

theorem unitExponent_basisVector (j : T.UnitIndex) (t : Fin T.numCoords ⊕ T.UnitIndex ⊕ Fin T.numExtra) :
    T.unitShifted j (T.exponentVectors t) = if (.inr (.inl j) : Fin T.numCoords ⊕ T.UnitIndex ⊕ Fin T.numExtra) = t then 1 else 0 := by
  exact T.dual (.inr (.inl j)) t

theorem monomial_mem_of_exponents_nonneg (hC : GoodChart X) (p : Fin X.dim → ℤ) (hw : X.weight p = 0) (hx : ∀ i, 0 ≤ T.coordShifted i p)
    (hu : ∀ j, 0 ≤ T.unitShifted j p) : X.monomial p ∈ R := by
  obtain ⟨-, -, hT⟩ := hC
  obtain ⟨-, -, -, hmem⟩ := hT N sg R D T
  exact (hmem p hw).2 (show X.weight p = 0 ∧ (∀ i, 0 ≤ T.coordShifted i p) ∧ ∀ j, 0 ≤ T.unitShifted j p from ⟨hw, hx, hu⟩)

theorem exponents_nonneg_of_monomial_mem (hC : GoodChart X) (p : Fin X.dim → ℤ) (hw : X.weight p = 0) (h : X.monomial p ∈ R) :
    (∀ i, 0 ≤ T.coordShifted i p) ∧ ∀ j, 0 ≤ T.unitShifted j p := by
  obtain ⟨-, -, hT⟩ := hC
  obtain ⟨-, -, -, hmem⟩ := hT N sg R D T
  obtain ⟨-, h1, h2⟩ : X.weight p = 0 ∧ (∀ i, 0 ≤ T.coordShifted i p) ∧ ∀ j, 0 ≤ T.unitShifted j p :=
    (hmem p hw).1 h
  exact ⟨h1, h2⟩

theorem monomial_isUnitIn_of_exponents_zero (hC : GoodChart X) (p : Fin X.dim → ℤ) (hw : X.weight p = 0) (hx : ∀ i, T.coordShifted i p = 0)
    (hu : ∀ j, T.unitShifted j p = 0) : _root_.Desingularization.LogRegularModels.IsUnitIn R (X.monomial p) := by
  obtain ⟨-, -, hT⟩ := hC
  obtain ⟨-, -, hunit, -⟩ := hT N sg R D T
  have h := hunit p hw
  simpa [hx, hu] using h

theorem weight_basisVector (t : Fin T.numCoords ⊕ T.UnitIndex ⊕ Fin T.numExtra) : X.weight (T.exponentVectors t) = 0 := by
  exact T.mem_maximal t

private lemma isUnitIn_coe_iff (x : R) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R (x : K) ↔ IsUnit x := by
  simp only [_root_.Desingularization.LogRegularModels.IsUnitIn]
  constructor
  · rintro ⟨-, hne, hinv⟩
    refine isUnit_iff_exists_inv.mpr ⟨⟨(x : K)⁻¹, hinv⟩, ?_⟩
    apply Subtype.ext
    simp [hne]
  · rintro ⟨u, rfl⟩
    have hmul : ((u : R) : K) * (((u⁻¹ : Rˣ) : R) : K) = 1 := by
      have := congrArg (fun y : R => (y : K)) u.mul_inv
      exact this
    refine ⟨(u : R).2, ?_, ?_⟩
    · intro h0
      rw [h0, zero_mul] at hmul
      exact zero_ne_one hmul
    · rw [inv_eq_of_mul_eq_one_right hmul]
      exact ((u⁻¹ : Rˣ) : R).2

theorem exists_regular_parameters (hC : GoodChart X) :
    ∃ (_ : IsRegularLocalRing R) (d : ℕ) (Y : Fin T.numCoords ⊕ T.UnitIndex ⊕ Fin d → R),
      (∀ i, (Y (.inl i) : K) = T.coordinate i) ∧ (∀ j, (Y (.inr (.inl j)) : K) = T.unit j) ∧
      (∀ (h : IsRegularLocalRing R), Ideal.span (Set.range Y) = maximalIdeal R) ∧
      ringKrullDim R = (Fintype.card (Fin T.numCoords ⊕ T.UnitIndex ⊕ Fin d) : WithBot ℕ∞) := by
  obtain ⟨-, -, hT⟩ := hC
  obtain ⟨hreg, ⟨d, zz, hzz, hnon, hdim⟩, -, -⟩ := hT N sg R D T
  have hc : ∀ i, T.coordinate i ∈ R := fun i => by
    have h := T.coordinate_nonunit i
    simp only [_root_.Desingularization.LogRegularModels.nonUnits, Set.mem_ofPred_eq] at h
    exact h.1
  have hu : ∀ j, T.unit j ∈ R := fun j => by
    have h := T.unit_nonzero j
    simp only [_root_.Desingularization.LogRegularModels.nonUnits, Set.mem_ofPred_eq] at h
    exact h.1
  let Y : Fin T.numCoords ⊕ T.UnitIndex ⊕ Fin d → R :=
    Sum.elim (fun i => ⟨T.coordinate i, hc i⟩) (Sum.elim (fun j => ⟨T.unit j, hu j⟩) (fun l => ⟨zz l, hzz l⟩))
  refine ⟨hreg, d, Y, fun i => rfl, fun j => rfl, ?_, ?_⟩
  · intro _h
    have hrange : (Set.range fun t => ((Y t : R) : K)) =
        Set.range T.coordinate ∪ Set.range T.unit ∪ Set.range zz := by
      ext x
      simp [Y, Sum.exists, or_assoc]
    ext x
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    have key2 : x ∈ Ideal.span (Set.range Y) ↔
        (x : K) ∈ Submodule.span R (Set.range fun t => ((Y t : R) : K)) := by
      have hmap : Submodule.span R (Set.range fun t => ((Y t : R) : K)) =
          Submodule.map (Algebra.linearMap R K) (Ideal.span (Set.range Y)) := by
        change _ = Submodule.map (Algebra.linearMap R K) (Submodule.span R (Set.range Y))
        rw [Submodule.map_span, ← Set.range_comp]
        rfl
      rw [hmap, Submodule.mem_map]
      constructor
      · intro hx
        exact ⟨x, hx, rfl⟩
      · rintro ⟨y, hy, hyx⟩
        have hyx' : y = x := Subtype.ext hyx
        exact hyx' ▸ hy
    have hmem : (x : K) ∈ Submodule.span R (Set.range T.coordinate ∪ Set.range T.unit ∪ Set.range zz) ↔
        (x : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
      rw [hnon]
      exact Iff.rfl
    rw [key2, hrange, hmem]
    simp only [_root_.Desingularization.LogRegularModels.nonUnits, Set.mem_ofPred_eq, isUnitIn_coe_iff, SetLike.coe_mem, true_and]
  · rw [hdim]
    simp [Fintype.card_sum, add_assoc]

end

end Desingularization.WeakFactorization.ToricChartMonomials
