import Desingularization.WeakFactorization.LeadingMonomials.UnitFactorShape
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators

namespace Desingularization.WeakFactorization.LeadingMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.ToricTowers

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {X : ToricChart k K} {N : ℕ} {sg : ℤ} {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K}

def chartMonomial (T : ToricBasis X) (o : Option T.UnitIndex) (e : Fin T.numCoords → ℕ) : K := (∏ i, T.coordinate i ^ e i) * Option.elim o 1 T.unit

theorem chartMonomial_ne_zero (T : ToricBasis X) (o : Option T.UnitIndex) (e : Fin T.numCoords → ℕ) : chartMonomial T o e ≠ 0 := by
  unfold chartMonomial
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ ?_) ?_
  · rw [ToricBasis.coordinate.eq_1]
    exact monomial_ne_zero X _
  · cases o with
    | none => exact one_ne_zero
    | some j =>
      show T.unit j ≠ 0
      rw [ToricBasis.unit.eq_1]
      exact monomial_ne_zero X _

theorem mul_mem_spanIn {A : Set K} {ρ y : K} (hρ : ρ ∈ R) (hy : y ∈ _root_.Desingularization.LogRegularModels.spanIn R A) :
    ρ * y ∈ _root_.Desingularization.LogRegularModels.spanIn R A := by
  simp only [_root_.Desingularization.LogRegularModels.spanIn.eq_1, SetLike.mem_coe] at hy ⊢
  have h := (Submodule.span (↥R) A).smul_mem (⟨ρ, hρ⟩ : ↥R) hy
  simpa [Subalgebra.smul_def] using h

theorem spanIn_subset_of_subset {A B : Set K} (h : A ⊆ _root_.Desingularization.LogRegularModels.spanIn R B) : _root_.Desingularization.LogRegularModels.spanIn R A ⊆ _root_.Desingularization.LogRegularModels.spanIn R B := by
  simp only [_root_.Desingularization.LogRegularModels.spanIn.eq_1] at h ⊢
  exact SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr h)

variable (T : ToricChartData X N sg R D)

private theorem mem_spanIn_of_mem {A : Set K} {x : K} (hx : x ∈ A) :
    x ∈ _root_.Desingularization.LogRegularModels.spanIn R A := by
  simp only [_root_.Desingularization.LogRegularModels.spanIn.eq_1]
  exact Submodule.subset_span hx

theorem weightIdeal_eq_span_atMostOneUnitFactor (hX : GoodChart X) (hN : 0 < N) {Λ : Finset ℤ} {r : ℕ}
    (hΛ : ∀ j, IsVariableCoordinate X j → X.weight (variableExponent X j) ∈ Λ) (hH : LevelCondition T Λ r) (cf : CoefficientFamily T)
    (hlt : ∀ l i, T.coordinateExponent i (cf.coefficient l) < 1) {S : Finset ℤ} (hS : S ⊆ Λ) (hcard : S.card + r = Λ.card) (w : ℤ) :
    coefficientIdeal X cf.coefficient S w R = _root_.Desingularization.LogRegularModels.spanIn R (X.monomial '' {z | ∃ m' ∈ X.exponentCone, X.weight m' ∈ S ∧ AtMostOneUnitFactor T m' ∧ z = weightShift X cf.coefficient w m'}) := by
  have hG := hX
  rw [GoodChart.eq_1] at hG
  rw [coefficientIdeal.eq_1]
  apply Set.Subset.antisymm
  · apply spanIn_subset_of_subset
    rintro _ ⟨f, ⟨m, hm, hmS, rfl⟩, rfl⟩
    obtain ⟨m', hm', hm'S, hA, hQ, hF⟩ := exists_atMostOneUnitFactor_le T hN hΛ hH hS hcard m hm hmS
    have hd := weightShift_sub_mem_cone cf hN hlt w hQ hF
    have hd0 : X.weight (weightShift X cf.coefficient w m - weightShift X cf.coefficient w m') = 0 := by
      have hd' := hd
      rw [ToricBasis.exponentSet.eq_1] at hd'
      exact hd'.1
    have hmemR : X.monomial (weightShift X cf.coefficient w m - weightShift X cf.coefficient w m') ∈ R :=
      ((hG.2.2 N sg R D T).2.2.2 _ hd0).mpr hd
    have heq : X.monomial (m + cf.coefficient (w - X.weight m) - cf.coefficient w) =
        X.monomial (weightShift X cf.coefficient w m - weightShift X cf.coefficient w m') *
          X.monomial (weightShift X cf.coefficient w m') := by
      rw [← monomial_add, sub_add_cancel]
      rfl
    rw [heq]
    exact mul_mem_spanIn hmemR (mem_spanIn_of_mem ⟨_, ⟨m', hm', hm'S, hA, rfl⟩, rfl⟩)
  · apply spanIn_subset_of_subset
    rintro _ ⟨f, ⟨m, hm, hmS, -, rfl⟩, rfl⟩
    exact mem_spanIn_of_mem ⟨weightShift X cf.coefficient w m, ⟨m, hm, hmS, rfl⟩, rfl⟩

theorem monomial_weightShift_eq_unit_mul (hX : GoodChart X) (hN : 0 < N) (cf : CoefficientFamily T) (hlt : ∀ l i, T.coordinateExponent i (cf.coefficient l) < 1) (w : ℤ)
    {m : Fin X.dim → ℤ} (hm : m ∈ X.exponentCone) (o : Option T.UnitIndex) (ho : ∀ j : T.UnitIndex, m j = if o = some j then 1 else 0) :
    ∃ ρ, _root_.Desingularization.LogRegularModels.IsUnitIn R ρ ∧
      X.monomial (weightShift X cf.coefficient w m) = ρ * chartMonomial T.toToricBasis o (fun i => (T.coordShifted i (weightShift X cf.coefficient w m)).toNat) := by
  classical
  have hG := hX
  rw [GoodChart.eq_1] at hG
  have hz0 : X.weight (weightShift X cf.coefficient w m) = 0 := weight_weightShift X cf.weight w m
  have hzc := weightShift_mem_cone cf hN hlt w hm
  rw [ToricBasis.exponentSet.eq_1] at hzc
  obtain ⟨-, hzi, -⟩ := hzc
  have hu := (hG.2.2 N sg R D T).2.2.1 _ hz0
  have hj : ∀ j : T.UnitIndex, (T.unitShifted j) (weightShift X cf.coefficient w m) = if o = some j then 1 else 0 :=
    fun j => by rw [T.unit_exponent j _ hz0, weightShift_apply_unit cf w m j, ho j]
  have hchart : chartMonomial T.toToricBasis o (fun i => (T.coordShifted i (weightShift X cf.coefficient w m)).toNat) =
      (∏ i, T.coordinate i ^ (T.coordShifted i) (weightShift X cf.coefficient w m)) *
        ∏ j, T.unit j ^ (T.unitShifted j) (weightShift X cf.coefficient w m) := by
    unfold chartMonomial
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [← zpow_natCast, Int.toNat_of_nonneg (hzi i)]
    · simp only [hj]
      cases o with
      | none => simp
      | some j0 =>
        rw [Finset.prod_eq_single j0 (fun j _ hne => by simp [Ne.symm hne]) (fun h => absurd (Finset.mem_univ _) h)]
        simp
  have hden0 := chartMonomial_ne_zero T.toToricBasis o (fun i => (T.coordShifted i (weightShift X cf.coefficient w m)).toNat)
  rw [hchart] at hden0
  refine ⟨_, hu, ?_⟩
  rw [hchart]
  exact (div_mul_cancel₀ _ hden0).symm

def exponentSet (cf : CoefficientFamily T) (S : Finset ℤ) (w : ℤ) : Set (Option T.UnitIndex × (Fin T.numCoords → ℕ)) :=
  {p | ∃ m' ∈ X.exponentCone, X.weight m' ∈ S ∧ (∀ j : T.UnitIndex, m' j = if p.1 = some j then 1 else 0) ∧
    p.2 = fun i => (T.coordShifted i (weightShift X cf.coefficient w m')).toNat}

theorem span_atMostOneUnitFactor_eq_span_chartMonomial (hX : GoodChart X) (hN : 0 < N) (cf : CoefficientFamily T) (hlt : ∀ l i, T.coordinateExponent i (cf.coefficient l) < 1)
    (S : Finset ℤ) (w : ℤ) :
    _root_.Desingularization.LogRegularModels.spanIn R (X.monomial '' {z | ∃ m' ∈ X.exponentCone, X.weight m' ∈ S ∧ AtMostOneUnitFactor T m' ∧ z = weightShift X cf.coefficient w m'}) =
      _root_.Desingularization.LogRegularModels.spanIn R ((fun p => chartMonomial T.toToricBasis p.1 p.2) '' exponentSet T cf S w) := by
  apply Set.Subset.antisymm
  · apply spanIn_subset_of_subset
    rintro _ ⟨z, ⟨m', hm', hm'S, ⟨o, ho⟩, rfl⟩, rfl⟩
    obtain ⟨ρ, hρ, heq⟩ := monomial_weightShift_eq_unit_mul T hX hN cf hlt w hm' o ho
    rw [_root_.Desingularization.LogRegularModels.IsUnitIn.eq_1] at hρ
    rw [heq]
    exact mul_mem_spanIn hρ.1 (mem_spanIn_of_mem ⟨(o, _), ⟨m', hm', hm'S, ho, rfl⟩, rfl⟩)
  · apply spanIn_subset_of_subset
    rintro _ ⟨⟨o, e⟩, ⟨m', hm', hm'S, ho, he⟩, rfl⟩
    simp only at ho he
    subst he
    obtain ⟨ρ, hρ, heq⟩ := monomial_weightShift_eq_unit_mul T hX hN cf hlt w hm' o ho
    rw [_root_.Desingularization.LogRegularModels.IsUnitIn.eq_1] at hρ
    show chartMonomial T.toToricBasis o _ ∈ _
    have hinv : chartMonomial T.toToricBasis o (fun i => (T.coordShifted i (weightShift X cf.coefficient w m')).toNat) =
        ρ⁻¹ * X.monomial (weightShift X cf.coefficient w m') := by
      rw [heq, inv_mul_cancel_left₀ hρ.2.1]
    rw [hinv]
    exact mul_mem_spanIn hρ.2.2 (mem_spanIn_of_mem ⟨_, ⟨m', hm', hm'S, ⟨o, ho⟩, rfl⟩, rfl⟩)

theorem exists_finite_monomial_generators {T : ToricBasis X} (hxs : ∀ i, T.coordinate i ∈ R) (E : Set (Option T.UnitIndex × (Fin T.numCoords → ℕ))) :
    ∃ nn : Option T.UnitIndex → Finset (Fin T.numCoords → ℕ),
      _root_.Desingularization.LogRegularModels.spanIn R ((fun p => chartMonomial T p.1 p.2) '' E) =
        _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ o, ∃ e ∈ nn o, f = (∏ i, T.coordinate i ^ e i) * Option.elim o 1 T.unit} := by
  classical
  have hfin : ∀ o : Option T.UnitIndex,
      {e : Fin T.numCoords → ℕ | Minimal (· ∈ {e' : Fin T.numCoords → ℕ | (o, e') ∈ E}) e}.Finite := by
    intro o
    apply WellQuasiOrderedLE.finite_of_isAntichain
    intro a ha b hb hab hle
    exact hab (le_antisymm hle (hb.2 ha.1 hle))
  refine ⟨fun o => (hfin o).toFinset, Set.Subset.antisymm (spanIn_subset_of_subset ?_) (spanIn_subset_of_subset ?_)⟩
  · rintro _ ⟨⟨o, e⟩, hE, rfl⟩
    obtain ⟨b, hbe, hb⟩ := (Set.isPWO_of_wellQuasiOrderedLE {e' : Fin T.numCoords → ℕ | (o, e') ∈ E}).exists_le_minimal (a := e) hE
    have hsplit : chartMonomial T o e =
        (∏ i, T.coordinate i ^ (e i - b i)) * ((∏ i, T.coordinate i ^ b i) * Option.elim o 1 T.unit) := by
      unfold chartMonomial
      rw [← mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_add, Nat.sub_add_cancel (hbe i)]
    show chartMonomial T o e ∈ _
    rw [hsplit]
    exact mul_mem_spanIn (prod_mem fun i _ => pow_mem (hxs i) _)
      (mem_spanIn_of_mem ⟨o, b, (hfin o).mem_toFinset.mpr hb, rfl⟩)
  · rintro _ ⟨o, e, he, rfl⟩
    have hm := ((hfin o).mem_toFinset.mp he).1
    exact mem_spanIn_of_mem ⟨(o, e), hm, rfl⟩

theorem leading_monomial_test (hX : GoodChart X) (hN : 0 < N) {Λ : Finset ℤ} {r : ℕ}
    (hΛ : ∀ j, IsVariableCoordinate X j → X.weight (variableExponent X j) ∈ Λ) (hH : LevelCondition T Λ r) (cf : CoefficientFamily T)
    (hlt : ∀ l i, T.coordinateExponent i (cf.coefficient l) < 1) {S : Finset ℤ} (hS : S ⊆ Λ) (hcard : S.card + r = Λ.card) (w : ℤ) :
    IsLogMonomialWrtBasis T.toToricBasis (coefficientIdeal X cf.coefficient S w) R := by
  have hxs : ∀ i, T.coordinate i ∈ R := fun i => by
    have h := T.coordinate_nonunit i
    rw [_root_.Desingularization.LogRegularModels.nonUnits.eq_1] at h
    exact h.1
  rw [IsLogMonomialWrtBasis.eq_1, weightIdeal_eq_span_atMostOneUnitFactor T hX hN hΛ hH cf hlt hS hcard w,
    span_atMostOneUnitFactor_eq_span_chartMonomial T hX hN cf hlt S w]
  exact exists_finite_monomial_generators hxs _

end Desingularization.WeakFactorization.LeadingMonomials

namespace Desingularization.WeakFactorization.TorusChart
open Desingularization.WeakFactorization.ToricTowers

universe u

theorem leading_monomials_stage (k : Type u) [Field k] [PerfectField k] : Desingularization.WeakFactorization.ToricTowers.LogMonomialOfLevel' k := by
  rw [Desingularization.WeakFactorization.ToricTowers.LogMonomialOfLevel'.eq_1]
  intro K _ _ X N sg R D T Λ r hX hN _ hΛ hH cf hlt S hS hcard w
  exact Desingularization.WeakFactorization.LeadingMonomials.leading_monomial_test T hX hN hΛ hH cf hlt hS hcard w

end Desingularization.WeakFactorization.TorusChart
