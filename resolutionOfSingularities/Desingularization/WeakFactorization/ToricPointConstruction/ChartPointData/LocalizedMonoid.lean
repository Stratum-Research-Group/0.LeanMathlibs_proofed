import Desingularization.WeakFactorization.ToricPointConstruction.ChartPointData.Projection
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.ToricPointConstruction
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

namespace ChartPointData
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (D : ChartPointData k K)

theorem isUnitIn_one (R : Subalgebra k K) : _root_.Desingularization.LogRegularModels.IsUnitIn R 1 := by
  show (1 : K) ∈ R ∧ (1 : K) ≠ 0 ∧ (1 : K)⁻¹ ∈ R
  exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : _root_.Desingularization.LogRegularModels.IsUnitIn R a) (hb : _root_.Desingularization.LogRegularModels.IsUnitIn R b) : _root_.Desingularization.LogRegularModels.IsUnitIn R (a * b) := by
  obtain ⟨ha1, ha2, ha3⟩ := ha
  obtain ⟨hb1, hb2, hb3⟩ := hb
  show a * b ∈ R ∧ a * b ≠ 0 ∧ (a * b)⁻¹ ∈ R
  exact ⟨R.mul_mem ha1 hb1, mul_ne_zero ha2 hb2, by rw [mul_inv]; exact R.mul_mem ha3 hb3⟩

def unitExponents : Set (Fin D.chart.dim → ℤ) := {q | q ∈ D.generatedMonoid ∧ _root_.Desingularization.LogRegularModels.IsUnitIn D.point (D.chart.monomial q)}

def localizedMonoid : AddSubmonoid (Fin D.chart.dim → ℤ) where
  carrier := {x | ∃ u ∈ D.unitExponents, x + u ∈ D.generatedMonoid}
  zero_mem' := ⟨0, ⟨D.generatedMonoid.zero_mem, by rw [FreeFactorSplitting.monomial_zero]; exact isUnitIn_one D.point⟩, by simpa using D.generatedMonoid.zero_mem⟩
  add_mem' := by
    rintro x y ⟨u, ⟨hu, hu'⟩, hx⟩ ⟨v, ⟨hv, hv'⟩, hy⟩
    refine ⟨u + v, ⟨D.generatedMonoid.add_mem hu hv, by rw [FreeFactorSplitting.monomial_add]; exact isUnitIn_mul hu' hv'⟩, ?_⟩
    have : x + y + (u + v) = (x + u) + (y + v) := by abel
    rw [this]; exact D.generatedMonoid.add_mem hx hy

def reducedMonoid : AddSubmonoid (Fin D.chart.dim → ℤ) where
  carrier := {x | x ∈ D.localizedMonoid ∧ ∀ j ∈ D.freeIndices, x j = 0}
  zero_mem' := ⟨D.localizedMonoid.zero_mem, fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨D.localizedMonoid.add_mem hx hy, fun j hj => by rw [Pi.add_apply, hx' j hj, hy' j hj, add_zero]⟩

variable {D}

theorem generatedMonoid_le_localizedMonoid : D.generatedMonoid ≤ D.localizedMonoid := by
  intro x hx
  show ∃ u ∈ D.unitExponents, x + u ∈ D.generatedMonoid
  refine ⟨0, ⟨D.generatedMonoid.zero_mem, ?_⟩, by simpa using hx⟩
  rw [FreeFactorSplitting.monomial_zero]
  exact isUnitIn_one D.point

theorem neg_mem_localizedMonoid {u : Fin D.chart.dim → ℤ} (hu : u ∈ D.unitExponents) : -u ∈ D.localizedMonoid := by
  show ∃ v ∈ D.unitExponents, -u + v ∈ D.generatedMonoid
  exact ⟨u, hu, by simp⟩

theorem generatedMonoid_saturated : ∀ a, ∀ m : ℕ, 0 < m → m • a ∈ D.generatedMonoid → a ∈ D.generatedMonoid := by
  intro a m hm h
  exact CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation_of_nsmul_mem _ a m hm h

theorem localizedMonoid_saturated : ∀ a, ∀ m : ℕ, 0 < m → m • a ∈ D.localizedMonoid → a ∈ D.localizedMonoid := by
  intro a m hm ha
  obtain ⟨u, hu, hau⟩ := ha
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  refine ⟨u, hu, generatedMonoid_saturated (a + u) (k + 1) hm ?_⟩
  have e : (k + 1) • (a + u) = ((k + 1) • a + u) + k • u := by
    rw [smul_add, succ_nsmul u k, add_comm (k • u) u, ← add_assoc]
  rw [e]
  exact D.generatedMonoid.add_mem hau (D.generatedMonoid.nsmul_mem hu.1 k)

theorem monomial_mem_of_mem_localizedMonoid (H : D.Hypotheses) {x : Fin D.chart.dim → ℤ} (hx : x ∈ D.localizedMonoid) : D.chart.monomial x ∈ D.point := by
  obtain ⟨u, hu, hxu⟩ := hx
  have e : D.chart.monomial x = D.chart.monomial (x + u) * (D.chart.monomial u)⁻¹ := by
    rw [← FreeFactorSplitting.monomial_neg, ← FreeFactorSplitting.monomial_add]
    congr 1
    abel
  rw [e]
  exact D.point.mul_mem (monomial_mem_of_mem_generatedMonoid H hxu) hu.2.2.2

theorem zsmul_unitVector_mem_generatedMonoid (H : D.Hypotheses) {j : Fin D.chart.dim} (hj : j ∈ D.freeIndices)
    {c : ℤ} (hc : 0 ≤ c) : c • D.unitVector j ∈ D.generatedMonoid := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hc
  rw [natCast_zsmul]
  exact D.generatedMonoid.nsmul_mem (generatorSet_subset_generatedMonoid
    (unitVector_mem_generatorSet H (isVariableIndex_of_mem_freeIndices hj))) n

theorem sum_unitVector_mem_generatedMonoid (H : D.Hypotheses) (c : Fin D.chart.dim → ℤ) (hc : ∀ j ∈ D.freeIndices, 0 ≤ c j) : ∑ j ∈ D.freeIndices, c j • D.unitVector j ∈ D.generatedMonoid := by
  exact D.generatedMonoid.sum_mem fun j hj => zsmul_unitVector_mem_generatedMonoid H hj (hc j hj)

theorem unitExponents_apply_freeIndex (H : D.Hypotheses) {u : Fin D.chart.dim → ℤ} (hu : u ∈ D.unitExponents) : ∀ j ∈ D.freeIndices, u j = 0 := by
  intro j hj
  have h0 : 0 ≤ u j := nonneg_of_mem_generatedMonoid H hu.1 hj
  by_contra hne
  have hpos : 0 < u j := lt_of_le_of_ne h0 (Ne.symm hne)
  have hsum := Finset.add_sum_erase D.freeIndices (fun j' => u j' • D.unitVector j') hj
  have hsplit : u = (D.projection u + ∑ j' ∈ D.freeIndices.erase j, u j' • D.unitVector j') + u j • D.unitVector j := by
    rw [projection_apply, ← hsum]
    abel
  have ha : D.projection u + ∑ j' ∈ D.freeIndices.erase j, u j' • D.unitVector j' ∈ D.generatedMonoid :=
    D.generatedMonoid.add_mem (projection_mem_generatedMonoid H hu.1)
      (D.generatedMonoid.sum_mem fun j' hj' =>
        zsmul_unitVector_mem_generatedMonoid H (Finset.mem_of_mem_erase hj')
          (nonneg_of_mem_generatedMonoid H hu.1 (Finset.mem_of_mem_erase hj')))
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
  have hb : D.chart.monomial (u j • D.unitVector j) = D.chart.monomial (D.unitVector j) ^ n := by
    rw [hn, natCast_zsmul, FreeFactorSplitting.monomial_nsmul]
  have hunit := hu.2
  rw [hsplit, FreeFactorSplitting.monomial_add, mul_comm, hb] at hunit
  have hv : D.chart.monomial (D.unitVector j) ∈ D.point :=
    monomial_mem_of_mem_generatorSet H (unitVector_mem_generatorSet H (isVariableIndex_of_mem_freeIndices hj))
  have h1 := isUnitIn_of_mul (D.point.pow_mem hv n) (monomial_mem_of_mem_generatedMonoid H ha) hunit
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ'] at h1
  exact ((D.mem_freeIndices).1 hj).2 (isUnitIn_of_mul hv (D.point.pow_mem hv m) h1)

theorem nonneg_of_mem_localizedMonoid (H : D.Hypotheses) {x : Fin D.chart.dim → ℤ} (hx : x ∈ D.localizedMonoid) {j : Fin D.chart.dim} (hj : j ∈ D.freeIndices) : 0 ≤ x j := by
  obtain ⟨u, hu, hxu⟩ := hx
  have h1 := nonneg_of_mem_generatedMonoid H hxu hj
  have h2 := unitExponents_apply_freeIndex H hu j hj
  rw [Pi.add_apply, h2, add_zero] at h1
  exact h1

theorem weight_eq_zero_of_mem_localizedMonoid (H : D.Hypotheses) {x : Fin D.chart.dim → ℤ} (hx : x ∈ D.localizedMonoid) : D.chart.weight x = 0 := by
  obtain ⟨u, hu, hxu⟩ := hx
  have h1 := weight_eq_zero_of_mem_generatedMonoid H hxu
  have h2 := weight_eq_zero_of_mem_generatedMonoid H hu.1
  have e : D.chart.weight (x + u) = D.chart.weight x + D.chart.weight u := map_add D.chart.weightHom x u
  rw [e, h2, add_zero] at h1
  exact h1

theorem projection_mem_reducedMonoid (H : D.Hypotheses) {x : Fin D.chart.dim → ℤ} (hx : x ∈ D.localizedMonoid) : D.projection x ∈ D.reducedMonoid := by
  obtain ⟨u, hu, hxu⟩ := hx
  have hpu : D.projection u = u := projection_of_free (unitExponents_apply_freeIndex H hu)
  have h := projection_mem_generatedMonoid H hxu
  rw [map_add, hpu] at h
  show D.projection x ∈ D.localizedMonoid ∧ ∀ j ∈ D.freeIndices, D.projection x j = 0
  exact ⟨⟨u, hu, h⟩, fun j hj => projection_apply_freeIndex H x hj⟩

theorem reducedMonoid_le_localizedMonoid : D.reducedMonoid ≤ D.localizedMonoid := by
  intro x hx
  exact hx.1

theorem reducedMonoid_sup_closure_eq (H : D.Hypotheses) :
    (D.reducedMonoid ⊔ AddSubmonoid.closure (D.unitVector '' (D.freeIndices : Set (Fin D.chart.dim))) : AddSubmonoid (Fin D.chart.dim → ℤ)) = D.localizedMonoid := by
  apply le_antisymm
  · refine sup_le reducedMonoid_le_localizedMonoid ((AddSubmonoid.closure_le).2 ?_)
    rintro _ ⟨j, hj, rfl⟩
    exact generatedMonoid_le_localizedMonoid (generatorSet_subset_generatedMonoid
      (unitVector_mem_generatorSet H (isVariableIndex_of_mem_freeIndices hj)))
  · intro x hx
    have e : x = D.projection x + ∑ j ∈ D.freeIndices, x j • D.unitVector j := by
      rw [projection_apply, sub_add_cancel]
    rw [e]
    refine AddSubmonoid.add_mem _ (AddSubmonoid.mem_sup_left (projection_mem_reducedMonoid H hx))
      (AddSubmonoid.mem_sup_right ?_)
    refine AddSubmonoid.sum_mem _ fun j hj => ?_
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (nonneg_of_mem_localizedMonoid H hx hj)
    rw [hn, natCast_zsmul]
    exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_image_of_mem D.unitVector (Finset.mem_coe.2 hj))) n

end ChartPointData
end Desingularization.WeakFactorization.ToricPointConstruction
