import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SeminormOfCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltPointLift
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TubeSupremum
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryIdealNormRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GaussPointAxioms
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem adjoin_le_toricChart (B : Subalgebra k K) (E : Set K') :
    Algebra.adjoin k (((mapToExtensionField (K' := K') B : Subalgebra k K') : Set K') ∪ E) ≤ toricChart B E := fun x hx =>
  Algebra.subset_adjoin (isIntegral_algebraMap (R := Algebra.adjoin k (((mapToExtensionField (K' := K') B : Subalgebra k K') : Set K') ∪ E))
    (A := K') (x := ⟨x, hx⟩))

theorem algebraMap_mem_toricChart {B : Subalgebra k K} {E : Set K'} {a : K} (ha : a ∈ B) :
    algebraMap K K' a ∈ toricChart B E :=
  adjoin_le_toricChart B E (Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩))

theorem mem_toricChart_of_mem {B : Subalgebra k K} {E : Set K'} {χ : K'} (h : χ ∈ E) : χ ∈ toricChart B E :=
  adjoin_le_toricChart B E (Algebra.subset_adjoin (Or.inr h))
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem toFun_prod_of_mem (w : LocalSeminorm k K) {ι : Type*} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ∈ w.R) :
    (∏ i ∈ s, f i) ∈ w.R ∧ w.v (∏ i ∈ s, f i) = ∏ i ∈ s, w.v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp [w.one]⟩
  | insert a s ha ih =>
    have ih' := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfa := hf a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨mul_mem hfa ih'.1, by rw [w.mul _ hfa _ ih'.1, ih'.2]⟩

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 := ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

theorem toFun_prod_zpow_of_isUnitIn_of_ne_zero (w : LocalSeminorm k K) {ι : Type*} (s : Finset ι) (f : ι → K) (a : ι → ℤ)
    (hf : ∀ i ∈ s, a i ≠ 0 → IsUnitIn w.R (f i)) :
    IsUnitIn w.R (∏ i ∈ s, f i ^ a i) ∧ w.v (∏ i ∈ s, f i ^ a i) = ∏ i ∈ s, w.v (f i) ^ a i := by
  have hg : ∀ i ∈ s, IsUnitIn w.R (f i ^ a i) ∧ w.v (f i ^ a i) = w.v (f i) ^ a i := by
    intro i hi
    by_cases h0 : a i = 0
    · rw [h0, zpow_zero, zpow_zero, w.one]; exact ⟨isUnitIn_one _, rfl⟩
    · exact toFun_zpow w (hf i hi h0) (a i)
  have h := toFun_prod_of_isUnitIn w s (fun i => f i ^ a i) fun i hi => (hg i hi).1
  exact ⟨h.1, h.2.trans (Finset.prod_congr rfl fun i hi => (hg i hi).2)⟩
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']

theorem mem_of_isIntegral_of_isNormalVariety (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {W : PointSpace k K'} (hW : IsNormalVariety W) {R : Subalgebra k K'} (hR : R ∈ W) :
    ∀ x : K', IsIntegral R x → x ∈ R := by
  obtain ⟨⟨s, -, -, hsc, hsY⟩, -⟩ := hW
  have hR' := hR
  rw [hsY] at hR'
  obtain ⟨A1, hA1s, hRA1⟩ := Set.mem_iUnion₂.1 hR'
  exact (hB.pt ⟨A1, hsc A1 hA1s, hRA1⟩).2.1
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm
