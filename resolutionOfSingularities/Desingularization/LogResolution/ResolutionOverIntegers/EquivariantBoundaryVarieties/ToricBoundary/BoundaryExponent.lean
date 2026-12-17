import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.WeightLtSet
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.NonUnitExponents
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ReducedMonomialExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientMonomialIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RegularityOfEtaleQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialFreeLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularityOfSncCharts
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mem_spanIn_singleton {R : Subalgebra k K} {m x : K} : x ∈ spanIn R {m} ↔ ∃ r ∈ R, x = r * m := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

theorem pow_mul_mem_spanIn_of_pow_mem {R : Subalgebra k K} {x m m' : K} {n N : ℕ} (h1 : x ^ n ∈ spanIn R {m})
    (h2 : m ^ N ∈ spanIn R {m'}) : x ^ (n * N) ∈ spanIn R {m'} := by
  obtain ⟨r, hr, hre⟩ := mem_spanIn_singleton.1 h1
  obtain ⟨s, hs, hse⟩ := mem_spanIn_singleton.1 h2
  refine mem_spanIn_singleton.2 ⟨r ^ N * s, R.mul_mem (R.pow_mem hr N) hs, ?_⟩
  rw [pow_mul, hre, mul_pow, hse, mul_assoc]

theorem toFun_eq_one_of_isUnitIn {w : LocalSeminorm k K} {R : Subalgebra k K} (hc : w.IsCentredAt R) {u : K} (hu : IsUnitIn R u) : w.v u = 1 :=
  le_antisymm (hc.2 u hu.1).1 (not_lt.1 (fun h => (hc.2 u hu.1).2.1 h hu))

theorem toFun_unit_mul {w : LocalSeminorm k K} {R : Subalgebra k K} (hc : w.IsCentredAt R) {u m : K} (hu : IsUnitIn R u) (hm : m ∈ R) :
    w.v (u * m) = w.v m := by
  rw [w.mul _ (hc.1 hu.1) _ (hc.1 hm), toFun_eq_one_of_isUnitIn hc hu, one_mul]

noncomputable def boundaryExponent {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) : Fin C.r → ℤ := C.bdry.choose

theorem boundaryExponent_mem {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) : boundaryExponent C ∈ C.Q := C.bdry.choose_spec.1

theorem exists_nsmul_boundaryExponent_sub_mem {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) :
    ∀ a ∈ C.Q, ∃ n : ℕ, n • boundaryExponent C - a ∈ C.Q := C.bdry.choose_spec.2.1

theorem radicalIn_eq_radicalIn_boundaryExponent {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) :
    radicalIn R πR = radicalIn R {unitMonomial C.e (boundaryExponent C)} := C.bdry.choose_spec.2.2

theorem unitMonomial_mem_of_mem_monoid {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) {a : Fin C.r → ℤ} (ha : a ∈ C.Q) :
    unitMonomial C.e a ∈ R := C.mem a ha

theorem exists_pow_boundaryExponent_mem_spanIn {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) {q : Fin C.r → ℤ} (hq : q ∈ C.Q) :
    ∃ N : ℕ, unitMonomial C.e (boundaryExponent C) ^ N ∈ spanIn R {unitMonomial C.e q} := by
  obtain ⟨N, hN⟩ := exists_nsmul_boundaryExponent_sub_mem C q hq
  refine ⟨N, mem_spanIn_singleton.2 ⟨unitMonomial C.e (N • boundaryExponent C - q), unitMonomial_mem_of_mem_monoid C hN, ?_⟩⟩
  rw [← unitMonomial_nsmul, ← unitMonomial_add, sub_add_cancel]

theorem exists_pow_mem_spanIn_boundaryExponent {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (hπR : πR ⊆ R) {x : K} (hx : x ∈ πR) :
    ∃ n : ℕ, x ^ n ∈ spanIn R {unitMonomial C.e (boundaryExponent C)} := by
  have h : x ∈ radicalIn R πR := ⟨hπR hx, 1, by rw [pow_one]; exact Submodule.subset_span hx⟩
  rw [radicalIn_eq_radicalIn_boundaryExponent C] at h
  exact h.2

theorem unitMonomial_mem_boundaryMonoid {π : IdealSheaf k K} {R : Subalgebra k K} (C : LogCoordinates R (π R)) (hπR : π R ⊆ R)
    {q : Fin C.r → ℤ} (hq : q ∈ C.Q) : unitMonomial C.e q ∈ boundaryMonoid π R := by
  refine ⟨unitMonomial_mem_of_mem_monoid C hq, unitMonomial_ne_zero q, fun x hx => ⟨hπR hx, ?_⟩⟩
  obtain ⟨n, hn⟩ := exists_pow_mem_spanIn_boundaryExponent C hπR hx
  obtain ⟨N, hN⟩ := exists_pow_boundaryExponent_mem_spanIn C hq
  exact ⟨n * N, pow_mul_mem_spanIn_of_pow_mem hn hN⟩
end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussNorm
