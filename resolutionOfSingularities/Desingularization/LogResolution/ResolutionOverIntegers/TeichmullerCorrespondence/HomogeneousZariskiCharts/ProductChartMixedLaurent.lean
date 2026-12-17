import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ExtendByZeroZariskiChart
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ProductChartLaurent
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.DominationComapBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem isUnitIn_pow {R : Subalgebra Λ K} {y : K} (hy : IsUnitIn R y) (n : ℕ) : IsUnitIn R (y ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
  | succ n ih =>
    rw [pow_succ]
    exact ExistsZariskiChartOnPolynomialExtension.isUnitIn_mul ih hy

theorem isUnitIn_prod {R : Subalgebra Λ K} {ι : Type*} (s : Finset ι) (v : ι → K) (h : ∀ i ∈ s, IsUnitIn R (v i)) :
    IsUnitIn R (∏ i ∈ s, v i) :=
  Finset.prod_induction _ (IsUnitIn R) (fun _ _ ha hb => ExistsZariskiChartOnPolynomialExtension.isUnitIn_mul ha hb)
    ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩ h

theorem isUnitIn_inv {R : Subalgebra Λ K} {y : K} (hy : IsUnitIn R y) : IsUnitIn R y⁻¹ :=
  ⟨hy.2.2, inv_ne_zero hy.2.1, by rw [inv_inv]; exact hy.1⟩

end

section
variable {Λ K₁ K₂ : Type u} [CommRing Λ] [Field K₁] [Field K₂] [Algebra Λ K₁] [Algebra K₁ K₂] [Algebra Λ K₂]
  [IsScalarTower Λ K₁ K₂]

theorem awayMixedLaurentExtension_eq_laurentChart {r : ℕ} (A : Subalgebra Λ K₁) (h : K₁) (z : Fin (r + 0) → K₂) :
    awayMixedLaurentExtension A h z = laurentChart (adjoinInverse A h) (z : Fin r → K₂) := by
  rfl

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts
