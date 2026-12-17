import Desingularization.WeakFactorization.ToricCharts.Enlargement.CoefficientFamilyLift
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

end Desingularization.WeakFactorization.ToricTowers

namespace Desingularization.WeakFactorization.ToricCharts.Enlargement
open Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization
universe u
open Persistence
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def monomialExponent {X : ToricChart k K} (T : _root_.Desingularization.WeakFactorization.ToricTowers.ToricBasis X) (o : Option T.UnitIndex) (e : Fin T.numCoords → ℕ) : Fin X.dim → ℤ :=
  ∑ i, e i • T.exponentVectors (.inl i) + Option.elim o 0 (fun j => T.exponentVectors (.inr (.inl j)))

def unitIndexTransfer {X : ToricChart k K} (T T' : _root_.Desingularization.WeakFactorization.ToricTowers.ToricBasis X) (o : Option T.UnitIndex) : Option T'.UnitIndex :=
  o.bind (fun j => if h : j.1 ∈ T'.UnitIndex then some ⟨j.1, h⟩ else none)

lemma monomial_monomialExponent {X : ToricChart k K} (T : _root_.Desingularization.WeakFactorization.ToricTowers.ToricBasis X) (o : Option T.UnitIndex) (e : Fin T.numCoords → ℕ) :
    X.monomial (monomialExponent T o e) = (∏ i, T.coordinate i ^ e i) * Option.elim o 1 T.unit := by
  have key : ∀ a : Fin X.dim → ℤ, X.monomial a = ((Units.coeHom K).comp X.monomialHom) (Multiplicative.ofAdd a) :=
    fun _ => rfl
  cases o with
  | none =>
    simp only [monomialExponent, Option.elim, add_zero, mul_one, key, ofAdd_sum, ofAdd_nsmul, map_prod, map_pow]
    rfl
  | some j =>
    simp only [monomialExponent, Option.elim, key, ofAdd_add, ofAdd_sum, ofAdd_nsmul, map_mul, map_prod, map_pow]
    rfl

lemma weight_monomialExponent {X : ToricChart k K} (T : _root_.Desingularization.WeakFactorization.ToricTowers.ToricBasis X) (o : Option T.UnitIndex) (e : Fin T.numCoords → ℕ) : X.weight (monomialExponent T o e) = 0 := by
  have hw : ∀ t, X.weightHom (T.exponentVectors t) = 0 := T.mem_maximal
  show X.weightHom _ = 0
  cases o <;> simp only [monomialExponent, Option.elim, map_add, map_sum, map_nsmul, hw, smul_zero,
    Finset.sum_const_zero, add_zero]

lemma unitShifted_monomialExponent {X : ToricChart k K} (T : _root_.Desingularization.WeakFactorization.ToricTowers.ToricBasis X) (o : Option T.UnitIndex) (e : Fin T.numCoords → ℕ) (l : T.UnitIndex) :
    T.unitShifted l (monomialExponent T o e) = if o = some l then 1 else 0 := by
  cases o with
  | none =>
    simp only [ToricBasis.unitShifted, monomialExponent, Option.elim, add_zero, map_sum, map_nsmul, T.dual]
    simp
  | some j =>
    simp only [ToricBasis.unitShifted, monomialExponent, Option.elim, map_add, map_sum, map_nsmul, T.dual]
    by_cases h : j = l
    · subst h; simp
    · have h' : l ≠ j := fun e => h e.symm
      simp [h, h']

lemma spanIn_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) : _root_.Desingularization.LogRegularModels.spanIn R' (_root_.Desingularization.LogRegularModels.spanIn R S) = _root_.Desingularization.LogRegularModels.spanIn R' S := by
  show ((Submodule.span R' (Submodule.span R S : Set K) : Submodule R' K) : Set K) = (Submodule.span R' S : Set K)
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact Submodule.zero_mem _
    | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
    | smul a y _ hy =>
      have e : (a • y : K) = ((⟨a.1, h a.2⟩ : R') • y) := rfl
      rw [e]
      exact Submodule.smul_mem _ _ hy
  · exact Submodule.span_mono Submodule.subset_span

lemma spanIn_eq_of_associated {R : Subalgebra k K} {S S' : Set K}
    (h1 : ∀ s ∈ S, ∃ s' ∈ S', ∃ u, _root_.Desingularization.LogRegularModels.IsUnitIn R u ∧ s = u * s')
    (h2 : ∀ s' ∈ S', ∃ s ∈ S, ∃ u, _root_.Desingularization.LogRegularModels.IsUnitIn R u ∧ s = u * s') : _root_.Desingularization.LogRegularModels.spanIn R S = _root_.Desingularization.LogRegularModels.spanIn R S' := by
  show ((Submodule.span R S : Submodule R K) : Set K) = (Submodule.span R S' : Set K)
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro s hs
    obtain ⟨s', hs', u, hu, rfl⟩ := h1 s hs
    have e : u * s' = ((⟨u, hu.1⟩ : R) • s') := rfl
    rw [SetLike.mem_coe, e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hs')
  · rw [Submodule.span_le]
    intro s' hs'
    obtain ⟨s, hs, u, hu, hsu⟩ := h2 s' hs'
    have e : s' = ((⟨u⁻¹, hu.2.2⟩ : R) • s) := by
      show s' = u⁻¹ * s
      rw [hsu, inv_mul_cancel_left₀ hu.2.1]
    rw [SetLike.mem_coe, e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hs)

private lemma unitIndexTransfer_ite {X : ToricChart k K} (T T' : _root_.Desingularization.WeakFactorization.ToricTowers.ToricBasis X)
    (hF : T'.UnitIndex ⊆ T.UnitIndex) (o : Option T.UnitIndex) (j : T'.UnitIndex) :
    (if o = some ⟨j.1, hF j.2⟩ then (1 : ℤ) else 0) = if unitIndexTransfer T T' o = some j then 1 else 0 := by
  cases o with
  | none => simp [unitIndexTransfer]
  | some l =>
    by_cases hl : l.1 = j.1
    · have hl' : l = ⟨j.1, hF j.2⟩ := Subtype.ext hl
      subst hl'
      simp [unitIndexTransfer, j.2]
    · have h1 : (some l : Option T.UnitIndex) ≠ some ⟨j.1, hF j.2⟩ := by
        intro h; apply hl; cases h; rfl
      have h2 : unitIndexTransfer T T' (some l) ≠ some j := by
        simp only [unitIndexTransfer, Option.bind_some]
        split_ifs with h
        · intro h'; apply hl; cases h'; rfl
        · simp
      rw [if_neg h1, if_neg h2]

private lemma prod_zpow_ite_some {ι : Type*} [Fintype ι] [DecidableEq ι] (q : Option ι) (a : ι → K) :
    ∏ j, a j ^ (if q = some j then (1 : ℤ) else 0) = Option.elim q 1 a := by
  cases q with
  | none => simp
  | some j0 =>
    have : ∀ j, a j ^ (if some j0 = some j then (1 : ℤ) else 0) = if j0 = j then a j else 1 := by
      intro j; by_cases h : j0 = j <;> simp [h]
    simp only [this, Finset.prod_ite_eq, Finset.mem_univ, if_true, Option.elim]

lemma exists_isUnit_monomial_eq_mul {X : ToricChart k K} {N : ℕ} {sg : ℤ} {R R' : Subalgebra k K} {D D' : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (T : _root_.Desingularization.WeakFactorization.ToricTowers.ToricChartData X N sg R D) (T' : _root_.Desingularization.WeakFactorization.ToricTowers.ToricChartData X N sg R' D') (hC : _root_.Desingularization.WeakFactorization.ToricTowers.GoodChart X) (hRR : R ≤ R') (hF : T'.UnitIndex ⊆ T.UnitIndex)
    (o : Option T.UnitIndex) (e : Fin T.numCoords → ℕ) :
    ∃ u, _root_.Desingularization.LogRegularModels.IsUnitIn R' u ∧ (∏ i, T.coordinate i ^ e i) * Option.elim o 1 T.unit =
      u * ((∏ i, T'.coordinate i ^ (T'.coordShifted i (monomialExponent T.toToricBasis o e)).toNat) *
        Option.elim (unitIndexTransfer T.toToricBasis T'.toToricBasis o) 1 T'.unit) := by
  have hw : X.weight (monomialExponent T.toToricBasis o e) = 0 := weight_monomialExponent _ o e
  have hmon := monomial_monomialExponent T.toToricBasis o e
  have hmR : X.monomial (monomialExponent T.toToricBasis o e) ∈ R := by
    rw [hmon]
    refine Subalgebra.mul_mem _ (Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ ?_ _) ?_
    · exact (show _ ∧ _ from T.coordinate_nonunit i).1
    · cases o with
      | none => exact Subalgebra.one_mem _
      | some j => exact (show _ ∧ _ from T.unit_nonzero j).1
  have hG := hC.2.2 N sg R' D' T'
  obtain ⟨-, hc, -⟩ := (hG.2.2.2 _ hw).mp (hRR hmR)
  have hu := hG.2.2.1 _ hw
  refine ⟨_, hu, ?_⟩
  rw [← hmon]
  have hP1 : ∏ i, T'.coordinate i ^ (T'.coordShifted i (monomialExponent T.toToricBasis o e)) =
      ∏ i, T'.coordinate i ^ (T'.coordShifted i (monomialExponent T.toToricBasis o e)).toNat :=
    Finset.prod_congr rfl fun i _ => by rw [← zpow_natCast, Int.toNat_of_nonneg (hc i)]
  have hsh : ∀ j : T'.UnitIndex, T'.unitShifted j (monomialExponent T.toToricBasis o e) =
      if unitIndexTransfer T.toToricBasis T'.toToricBasis o = some j then 1 else 0 := by
    intro j
    rw [T'.unit_exponent j _ hw]
    have e2 := T.unit_exponent ⟨j.1, hF j.2⟩ _ hw
    rw [unitShifted_monomialExponent] at e2
    rw [show (monomialExponent T.toToricBasis o e) j.1 = (monomialExponent T.toToricBasis o e) (⟨j.1, hF j.2⟩ : T.UnitIndex).1 from rfl, ← e2]
    exact unitIndexTransfer_ite T.toToricBasis T'.toToricBasis hF o j
  have hP2 : ∏ j, T'.unit j ^ (T'.unitShifted j (monomialExponent T.toToricBasis o e)) =
      Option.elim (unitIndexTransfer T.toToricBasis T'.toToricBasis o) 1 T'.unit := by
    rw [Finset.prod_congr rfl fun j _ => by rw [hsh j]]
    exact prod_zpow_ite_some _ _
  have hne : (∏ i, T'.coordinate i ^ (T'.coordShifted i (monomialExponent T.toToricBasis o e))) *
      ∏ j, T'.unit j ^ (T'.unitShifted j (monomialExponent T.toToricBasis o e)) ≠ 0 := by
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ ?_)
      (Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ ?_)
    · exact Units.ne_zero _
    · exact Units.ne_zero _
  rw [← hP1, ← hP2, div_mul_cancel₀ _ hne]

end Desingularization.WeakFactorization.ToricCharts.Enlargement

namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization
universe u

open Persistence Desingularization.WeakFactorization.ToricCharts.Enlargement in
theorem logMonomialLift' (k : Type u) [Field k] [PerfectField k] : Desingularization.WeakFactorization.ToricTowers.LogMonomialLift k := by
  classical
  intro K _ _ X N sg R R' D D' II II' T T' hC hdom hF hII hII'
  obtain ⟨nn, hnn⟩ := hII
  refine ⟨fun o' => ((Finset.univ.filter fun o => unitIndexTransfer T.toToricBasis T'.toToricBasis o = o').biUnion
    fun o => (nn o).image fun e i => (T'.coordShifted i (monomialExponent T.toToricBasis o e)).toNat), ?_⟩
  rw [hII', hnn, spanIn_spanIn_of_le hdom.1]
  apply spanIn_eq_of_associated
  · rintro s ⟨o, e, he, rfl⟩
    obtain ⟨u, hu, hs⟩ := exists_isUnit_monomial_eq_mul T T' hC hdom.1 hF o e
    refine ⟨_, ⟨unitIndexTransfer T.toToricBasis T'.toToricBasis o, _, ?_, rfl⟩, u, hu, hs⟩
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨o, rfl, e, he, rfl⟩
  · rintro s' ⟨o', e', he', rfl⟩
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at he'
    obtain ⟨o, rfl, e, he, rfl⟩ := he'
    obtain ⟨u, hu, hs⟩ := exists_isUnit_monomial_eq_mul T T' hC hdom.1 hF o e
    exact ⟨_, ⟨o, e, he, rfl⟩, u, hu, hs⟩

end Desingularization.WeakFactorization.ToricTowers
