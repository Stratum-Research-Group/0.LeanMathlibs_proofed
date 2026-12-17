import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.LogCoordinatesAscend
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.DimensionFormula
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.DimensionFormulaAtPoint
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecPropertiesHold
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.WeightedProductChart
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_monoid_iff_nonneg_of_one_mem {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LogCoordinates R πR) (h1 : (1 : K) ∈ πR) :
    ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i := by
  have hE : ∀ a ∈ C.Q, a ≠ 0 → ((∏ i, C.e i ^ a i : Kˣ) : K) ∈ nonUnitsIn R := fun a ha ha0 => by
    rw [C.maxl]; exact Submodule.subset_span (Or.inl ⟨a, ha, ha0, rfl⟩)
  obtain ⟨a₀, ha₀, hord, hrad⟩ := C.bdry
  have h0 : a₀ = 0 := by
    by_contra hne
    have hm := hE a₀ ha₀ hne
    have h1r : (1 : K) ∈ radicalIn R πR := ⟨one_mem R, 1, by rw [pow_one]; exact Submodule.subset_span h1⟩
    rw [hrad] at h1r
    obtain ⟨n, hn⟩ := h1r.2
    rw [one_pow] at hn
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hn
    rw [Subalgebra.smul_def] at hr
    apply hm.2
    refine ⟨hm.1, Units.ne_zero _, ?_⟩
    rw [inv_eq_of_mul_eq_one_left hr]
    exact r.2
  have hQ0 : ∀ a ∈ C.Q, a = 0 := by
    intro a ha
    by_contra hne
    obtain ⟨n, hn⟩ := hord a ha
    rw [h0, smul_zero, zero_sub] at hn
    have h1' := hE a ha hne
    have h2 := hE (-a) hn (neg_ne_zero.2 hne)
    apply h1'.2
    refine ⟨h1'.1, Units.ne_zero _, ?_⟩
    have e1 : (∏ i, C.e i ^ (-a) i : Kˣ) = (∏ i, C.e i ^ a i)⁻¹ := by
      simp [Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib]
    rw [← Units.val_inv_eq_inv_val, ← e1]
    exact h2.1
  have htop : ∀ a : Fin C.r → ℤ, a = 0 := by
    intro a
    have hmem : a ∈ AddSubgroup.closure (C.Q : Set (Fin C.r → ℤ)) := C.gen ▸ AddSubgroup.mem_top a
    induction hmem using AddSubgroup.closure_induction with
    | mem x hx => exact hQ0 x hx
    | zero => rfl
    | add x y _ _ hx hy => rw [hx, hy, add_zero]
    | neg x _ hx => rw [hx, neg_zero]
  intro a
  rw [htop a]
  exact ⟨fun _ _ => le_refl 0, fun _ => C.Q.zero_mem⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.WeightedProductChart
