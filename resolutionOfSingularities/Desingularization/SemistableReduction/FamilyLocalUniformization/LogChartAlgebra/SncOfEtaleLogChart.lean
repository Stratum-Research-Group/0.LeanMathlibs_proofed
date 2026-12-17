import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.GoodLocusNeighborhoods
import Desingularization.SemistableReduction.LogChartAlgebra.ExponentLatticeNormalForm
import Desingularization.SemistableReduction.LogChartAlgebra.UnitMonomialsAndSaturation
open scoped BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.GoodLocus
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (a + b) = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e b := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 2; funext i; rw [Pi.add_apply, zpow_add]

theorem laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e 0 = 1 := by simp [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial]

theorem isUnitIn_of_isUnitIn_mul_left {R : Subalgebra k K} {x y : K} (hx : x ∈ R) (hy : y ∈ R) (h : Desingularization.LogRegularModels.IsUnitIn R (x * y)) : Desingularization.LogRegularModels.IsUnitIn R x := by
  obtain ⟨-, h0, hi⟩ := h
  have hx0 : x ≠ 0 := left_ne_zero_of_mul h0
  have hy0 : y ≠ 0 := right_ne_zero_of_mul h0
  refine ⟨hx, hx0, ?_⟩
  have : x⁻¹ = y * (x * y)⁻¹ := by rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hy0, mul_one]
  rw [this]; exact R.mul_mem hy hi

theorem snc_of_isEtaleLogChart_of_mem_spec (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hCG : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartPointHasLogCoord k) (hUnitExpMemUnitFaceGroup : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.UnitMonomialExponentMemUnitFaceGroup k) (hSI : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncIffMonoidFree k) {π : Desingularization.LogRegularModels.IdealSheaf k K}
    {A R0 : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K}
    {W : Fin d → K} {a₀ : Fin r → ℤ} (hL : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart π A e Q y W a₀) (hQ : ∀ a, a ∈ Q ↔ ∀ i, 0 ≤ a i)
    (h0 : R0 ∈ Desingularization.LogRegularModels.spec A) : Desingularization.LogRegularModels.IsRegularWithNormalCrossings π R0 := by
  classical
  obtain ⟨C', φ, hsurj, hQ', hface, hunit, -⟩ := hCG K π _ _ _ _ _ _ _ _ _ hL R0 h0
  have hpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R0 := ⟨A, hL.1, h0⟩
  have hmem : ∀ a ∈ Q, Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a ∈ R0 := by
    obtain ⟨hle, -⟩ := hL.2.2.2.2.1
    intro a ha
    exact (hB.spec_iff.1 h0).2.1 (hle (Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, ha, rfl⟩))))
  let T : Set (Fin r) := {i | IsUnitIn R0 (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (Pi.single i 1))}
  have hsQ : ∀ i, (Pi.single i 1 : Fin r → ℤ) ∈ Q := fun i => (hQ _).2 fun j => by
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  have hker : ∀ a, φ a = 0 ↔ ∀ i ∉ T, a i = 0 := by
    intro a
    constructor
    · intro ha
      have hu : Desingularization.LogRegularModels.IsUnitIn R0 (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a) := by simpa [ha, Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.GoodLocus.laurentMonomial_zero] using hunit a
      have hc := hUnitExpMemUnitFaceGroup K π _ _ _ _ _ _ _ _ _ hL R0 h0 a hu
      let Z : AddSubgroup (Fin r → ℤ) :=
        { carrier := {a | ∀ i ∉ T, a i = 0}
          add_mem' := fun {x y} hx hy i hi => by simp [hx i hi, hy i hi]
          zero_mem' := fun i _ => rfl
          neg_mem' := fun {x} hx i hi => by simp [hx i hi] }
      have hle : AddSubgroup.closure {b | b ∈ Q ∧ Desingularization.LogRegularModels.IsUnitIn R0 (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e b)} ≤ Z := by
        rw [AddSubgroup.closure_le]
        rintro b ⟨hbQ, hbU⟩ i hi
        by_contra hne
        apply hi
        have hpos : 0 < b i := lt_of_le_of_ne ((hQ b).1 hbQ i) (Ne.symm hne)
        have hrest : b - Pi.single i 1 ∈ Q := (hQ _).2 fun j => by
          by_cases h : j = i
          · subst h; simp; omega
          · simp [h]; exact (hQ b).1 hbQ j
        have hb : b = Pi.single i 1 + (b - Pi.single i 1) := by abel
        rw [hb, Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.GoodLocus.laurentMonomial_add] at hbU
        exact Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.GoodLocus.isUnitIn_of_isUnitIn_mul_left (hmem _ (hsQ i)) (hmem _ hrest) hbU
      exact hle hc
    · intro ha
      rw [← Finset.univ_sum_single a, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i ∈ T
      · have hs : (Pi.single i (a i) : Fin r → ℤ) = a i • Pi.single i (1 : ℤ) := by
          ext j; by_cases h : j = i
          · subst h; simp
          · simp [h]
        rw [hs, map_zsmul, (hface _ (hsQ i)).2 hi, smul_zero]
      · rw [ha i hi, Pi.single_zero, map_zero]
  rw [hSI K π R0 hpt C', hQ']
  exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.GoodLocus.exists_addEquiv_mem_map_iff_nonneg Q hQ φ hsurj T hker

end Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.GoodLocus
