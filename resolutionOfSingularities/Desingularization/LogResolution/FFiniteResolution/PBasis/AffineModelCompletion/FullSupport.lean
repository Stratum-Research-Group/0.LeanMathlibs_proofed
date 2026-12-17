import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CompletionChartPropositions
open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

universe u

theorem prod_zpow_eq_zpow_sum {ι : Type*} {y : ℝ≥0} (hy : y ≠ 0) (s : Finset ι) (e : ι → ℤ) :
    ∏ j ∈ s, y ^ e j = y ^ (∑ j ∈ s, e j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add₀ hy]

theorem hasFullSupport : HasFullSupport.{u} := by
  intro Ω _ w r x z g a hx hz hg hza i
  classical
  by_contra hcon
  push Not at hcon
  let A : Matrix (Fin r) (Fin r) ℤ := Matrix.of a
  have hdet : A.det = 0 := Matrix.det_eq_zero_of_column_eq_zero i (fun j => hcon j)
  obtain ⟨c, hc0, hcA⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  apply hc0
  apply hz.2 c
  have hx0 : ∀ i', w (x i') ≠ 0 := fun i' => (map_ne_zero w).mpr (hx.1 i')
  have hz' : ∀ j, w (z j) = ∏ i', w (x i') ^ a j i' := by
    intro j
    rw [hza j, map_mul, hg j, one_mul, map_prod]
    simp_rw [map_zpow₀]
  simp_rw [hz', ← Finset.prod_zpow, ← zpow_mul]
  rw [Finset.prod_comm]
  apply Finset.prod_eq_one
  intro i' _
  rw [prod_zpow_eq_zpow_sum (hx0 i')]
  have h1 : (∑ j, a j i' * c j) = Matrix.vecMul c A i' := by
    simp only [Matrix.vecMul, dotProduct, A, Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h1, hcA, Pi.zero_apply, zpow_zero]

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion
