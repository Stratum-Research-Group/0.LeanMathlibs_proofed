import Desingularization.WeakFactorization.ToricTowers.WallSideData
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrum
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricCharts.InitialChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (C : ToricChart k K)

theorem monomial_add (a b : Fin C.dim → ℤ) : C.monomial (a + b) = C.monomial a * C.monomial b := by
  simp only [ToricChart.monomial, ofAdd_add, map_mul, Units.val_mul]

theorem monomial_neg (a : Fin C.dim → ℤ) : C.monomial (-a) = (C.monomial a)⁻¹ := by
  simp only [ToricChart.monomial, ofAdd_neg, map_inv, Units.val_inv_eq_inv_val]

theorem monomial_nsmul (n : ℕ) (a : Fin C.dim → ℤ) : C.monomial (n • a) = C.monomial a ^ n := by
  simp only [ToricChart.monomial, ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val]

theorem monomial_sum {ι : Type*} (s : Finset ι) (f : ι → Fin C.dim → ℤ) :
    C.monomial (∑ i ∈ s, f i) = ∏ i ∈ s, C.monomial (f i) := by
  simp only [ToricChart.monomial, ofAdd_sum, map_prod, Units.coe_prod]

theorem weight_add (a b : Fin C.dim → ℤ) : C.weight (a + b) = C.weight a + C.weight b := by
  simp only [ToricChart.weight, map_add]

theorem weight_neg (a : Fin C.dim → ℤ) : C.weight (-a) = -C.weight a := by
  simp only [ToricChart.weight, map_neg]

theorem weight_sub (a b : Fin C.dim → ℤ) : C.weight (a - b) = C.weight a - C.weight b := by
  simp only [ToricChart.weight, map_sub]

theorem weight_zero : C.weight 0 = 0 := by
  simp only [ToricChart.weight, map_zero]

theorem weight_zsmul (z : ℤ) (a : Fin C.dim → ℤ) : C.weight (z • a) = z * C.weight a := by
  simp only [ToricChart.weight, map_zsmul, smul_eq_mul]

theorem weight_nsmul (z : ℕ) (a : Fin C.dim → ℤ) : C.weight (z • a) = z * C.weight a := by
  show C.weightHom (z • a) = z * C.weightHom a
  rw [map_nsmul, nsmul_eq_mul]

theorem weight_sum {ι : Type*} (s : Finset ι) (f : ι → Fin C.dim → ℤ) :
    C.weight (∑ i ∈ s, f i) = ∑ i ∈ s, C.weight (f i) := by
  simp only [ToricChart.weight, map_sum]

theorem weight_single (j : Fin C.dim) : C.weight (Pi.single j 1) = C.coordWeight j := by
  show ∑ i, C.coordWeight i * (Pi.single j (1 : ℤ) : Fin C.dim → ℤ) i = C.coordWeight j
  simp [Pi.single_apply]

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {C : ToricChart k K} {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
  (T : ToricPoint C R D)

def unitProjection : (Fin C.dim → ℤ) →+ (Fin C.dim → ℤ) where
  toFun m := m - ∑ j ∈ T.freeCoords, m j • T.freeGenerator j
  map_zero' := by simp
  map_add' a b := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel

def positiveCone : AddSubmonoid (Fin C.dim → ℤ) := T.faceMonoid ⊔ AddSubmonoid.closure (T.freeGenerator '' (T.freeCoords : Set (Fin C.dim)))

theorem unitVector_apply {j : Fin C.dim} (hj : j ∈ T.freeCoords) {j' : Fin C.dim} (hj' : j' ∈ T.freeCoords) :
    T.freeGenerator j j' = if j = j' then 1 else 0 := by
  split_ifs with h
  · subst h
    exact (T.freeGenerator_spec j hj).2.1
  · exact (T.freeGenerator_spec j hj).2.2 j' hj' (Ne.symm h)

theorem unitProjection_apply (m : Fin C.dim → ℤ) : unitProjection T m = m - ∑ j ∈ T.freeCoords, m j • T.freeGenerator j := rfl

theorem unitProjection_unitVector {j : Fin C.dim} (hj : j ∈ T.freeCoords) : unitProjection T (T.freeGenerator j) = 0 := by
  rw [unitProjection_apply, Finset.sum_eq_single_of_mem j hj]
  · rw [unitVector_apply T hj hj, if_pos rfl, one_smul, sub_self]
  · intro b hb hbj
    rw [unitVector_apply T hj hb, if_neg (Ne.symm hbj), zero_smul]

theorem unitProjection_of_apply_eq_zero {q : Fin C.dim → ℤ} (hq : ∀ j ∈ T.freeCoords, q j = 0) : unitProjection T q = q := by
  rw [unitProjection_apply, Finset.sum_eq_zero (fun j hj => by rw [hq j hj, zero_smul]), sub_zero]

theorem lattice_apply_unit_eq_zero {g : Fin C.dim → ℤ} (hg : g ∈ AddSubgroup.closure (T.faceMonoid : Set (Fin C.dim → ℤ))) :
    ∀ j ∈ T.freeCoords, g j = 0 := by
  intro j hj
  have hle : AddSubgroup.closure (T.faceMonoid : Set (Fin C.dim → ℤ)) ≤
      (Pi.evalAddMonoidHom (fun _ : Fin C.dim => ℤ) j).ker := by
    rw [AddSubgroup.closure_le]
    intro q hq
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
    exact T.faceMonoid_apply_freeCoords q hq j hj
  have h := AddMonoidHom.mem_ker.mp (hle hg)
  simpa using h

theorem weight_of_mem_lattice {g : Fin C.dim → ℤ} (hg : g ∈ AddSubgroup.closure (T.faceMonoid : Set (Fin C.dim → ℤ))) :
    C.weight g = 0 := by
  have hle : AddSubgroup.closure (T.faceMonoid : Set (Fin C.dim → ℤ)) ≤ C.weightHom.ker := by
    rw [AddSubgroup.closure_le]
    intro q hq
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
    exact T.weight_eq_zero_of_mem q hq
  exact AddMonoidHom.mem_ker.mp (hle hg)

theorem unitProjection_eq_zero_of_mem_closure {y : Fin C.dim → ℤ} (hy : y ∈ AddSubmonoid.closure (T.freeGenerator '' (T.freeCoords : Set (Fin C.dim)))) :
    unitProjection T y = 0 ∧ (∀ j ∈ T.freeCoords, 0 ≤ y j) ∧ C.weight y = 0 := by
  induction hy using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨j, hj0, rfl⟩ := hx
    have hj : j ∈ T.freeCoords := Finset.mem_coe.mp hj0
    refine ⟨unitProjection_unitVector T hj, fun j' hj' => ?_, (T.freeGenerator_spec j hj).1⟩
    rw [unitVector_apply T hj hj']
    split_ifs <;> norm_num
  | zero => exact ⟨map_zero _, fun j _ => le_refl _, weight_zero C⟩
  | add a b _ _ ha hb =>
    obtain ⟨ha1, ha2, ha3⟩ := ha
    obtain ⟨hb1, hb2, hb3⟩ := hb
    refine ⟨by rw [map_add, ha1, hb1, add_zero], fun j hj => ?_, by rw [weight_add, ha3, hb3, add_zero]⟩
    rw [Pi.add_apply]
    exact add_nonneg (ha2 j hj) (hb2 j hj)

theorem properties_of_mem_positiveCone {m : Fin C.dim → ℤ} (hm : m ∈ positiveCone T) :
    unitProjection T m ∈ T.faceMonoid ∧ (∀ j ∈ T.freeCoords, 0 ≤ m j) ∧ C.weight m = 0 := by
  obtain ⟨q, hq, y, hy, rfl⟩ := AddSubmonoid.mem_sup.mp
    (show m ∈ T.faceMonoid ⊔ AddSubmonoid.closure (T.freeGenerator '' (T.freeCoords : Set (Fin C.dim))) from hm)
  obtain ⟨hy1, hy2, hy3⟩ := unitProjection_eq_zero_of_mem_closure T hy
  refine ⟨?_, fun j hj => ?_, ?_⟩
  · rw [map_add, hy1, add_zero, unitProjection_of_apply_eq_zero T (T.faceMonoid_apply_freeCoords q hq)]
    exact hq
  · rw [Pi.add_apply, T.faceMonoid_apply_freeCoords q hq j hj, zero_add]
    exact hy2 j hj
  · rw [weight_add, T.weight_eq_zero_of_mem q hq, hy3, add_zero]

theorem eq_unitProjection_add_sum (m : Fin C.dim → ℤ) : m = unitProjection T m + ∑ j ∈ T.freeCoords, m j • T.freeGenerator j := by
  rw [unitProjection_apply, sub_add_cancel]

theorem mem_positiveCone_of {m : Fin C.dim → ℤ} (h1 : unitProjection T m ∈ T.faceMonoid) (h2 : ∀ j ∈ T.freeCoords, 0 ≤ m j) : m ∈ positiveCone T := by
  show m ∈ T.faceMonoid ⊔ AddSubmonoid.closure (T.freeGenerator '' (T.freeCoords : Set (Fin C.dim)))
  rw [eq_unitProjection_add_sum T m]
  refine AddSubmonoid.add_mem_sup h1 (AddSubmonoid.sum_mem _ fun j hj => ?_)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (h2 j hj)
  rw [hn, natCast_zsmul]
  exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hj))) _

theorem monomial_mem_of_mem_positiveCone (hA : C.adjoinMonomials (positiveCone T : Set (Fin C.dim → ℤ)) ≤ R) {m : Fin C.dim → ℤ} (hm : m ∈ positiveCone T) :
    C.monomial m ∈ R := by
  exact hA (Algebra.subset_adjoin (Set.mem_union_right _ ⟨m, hm, rfl⟩))

theorem isUnitIn_left_of_mul {x y : K} (hx : x ∈ R) (hy : y ∈ R) (hxy : _root_.Desingularization.LogRegularModels.IsUnitIn R (x * y)) : _root_.Desingularization.LogRegularModels.IsUnitIn R x := by
  unfold Desingularization.LogRegularModels.IsUnitIn at hxy ⊢
  obtain ⟨-, hne, hinv⟩ := hxy
  have hy0 : y ≠ 0 := right_ne_zero_of_mul hne
  refine ⟨hx, left_ne_zero_of_mul hne, ?_⟩
  have e : x⁻¹ = y * (x * y)⁻¹ := by
    rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hy0, mul_one]
  rw [e]
  exact R.mul_mem hy hinv

theorem isUnitIn_monomial_of_sub_mem (hA : C.adjoinMonomials (positiveCone T : Set (Fin C.dim → ℤ)) ≤ R) {m t : Fin C.dim → ℤ} (ht : t ∈ positiveCone T)
    (hmt : m - t ∈ positiveCone T) (hu : _root_.Desingularization.LogRegularModels.IsUnitIn R (C.monomial m)) : _root_.Desingularization.LogRegularModels.IsUnitIn R (C.monomial t) := by
  have h1 := monomial_mem_of_mem_positiveCone T hA ht
  have h2 := monomial_mem_of_mem_positiveCone T hA hmt
  have e : C.monomial m = C.monomial t * C.monomial (m - t) := by
    rw [← monomial_add]
    congr 1
    abel
  rw [e] at hu
  exact isUnitIn_left_of_mul h1 h2 hu

end

end Desingularization.WeakFactorization.ToricCharts.InitialChart
