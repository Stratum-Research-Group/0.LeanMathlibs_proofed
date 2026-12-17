import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.DirectionHypotheses
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ScaledDirectionTransfers
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Submodule
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_coe_iff {R : Subalgebra k K} (x : R) : IsUnitIn R (x : K) ↔ IsUnit x := by
  constructor
  · intro h
    exact IsUnit.of_mul_eq_one ⟨_, h.2.2⟩ (Subtype.ext (mul_inv_cancel₀ h.2.1))
  · rintro ⟨u, rfl⟩
    have e : ((u : R) : K) * ((u⁻¹ : Rˣ) : R) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
    have hne : ((u : R) : K) ≠ 0 := left_ne_zero_of_mul_eq_one e
    refine ⟨(u : R).2, hne, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right e]; exact ((u⁻¹ : Rˣ) : R).2

theorem isLocalRing_of_isLocalSubalgebra {R : Subalgebra k K} : IsLocalSubalgebra R → IsLocalRing R := by
  intro h
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  rcases h a a.2 with h | h
  · exact Or.inl ((isUnitIn_coe_iff a).1 h)
  · exact Or.inr ((isUnitIn_coe_iff (1 - a)).1 (by simpa using h))

theorem spanIn_nonUnitsIn {R : Subalgebra k K} (hR : IsLocalSubalgebra R) : spanIn R (nonUnitsIn R) = nonUnitsIn R := by
  have := isLocalRing_of_isLocalSubalgebra hR
  apply Set.Subset.antisymm _ (subset_span (R := R))
  intro x hx
  change x ∈ span R (nonUnitsIn R) at hx
  induction hx using span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨zero_mem _, fun h => h.2.1 rfl⟩
  | add x y _ _ a b =>
    refine ⟨add_mem a.1 b.1, fun h => ?_⟩
    have h' := (isUnitIn_coe_iff (⟨x, a.1⟩ + ⟨y, b.1⟩ : R)).1 h
    rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add h' with h'' | h''
    · exact a.2 ((isUnitIn_coe_iff _).2 h'')
    · exact b.2 ((isUnitIn_coe_iff _).2 h'')
  | smul r x _ a =>
    refine ⟨mul_mem r.2 a.1, fun h => a.2 ?_⟩
    have h' := (isUnitIn_coe_iff (r * ⟨x, a.1⟩ : R)).1 h
    exact (isUnitIn_coe_iff _).2 (isUnit_of_mul_isUnit_right h')

theorem spanIn_one (R : Subalgebra k K) : spanIn R {(1:K)} = (R : Set K) := by
  ext x
  simp only [spanIn, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
    exact a.2
  · intro hx
    exact ⟨⟨x, hx⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩

theorem add_mem_nonUnitsIn {R : Subalgebra k K} (hR : IsLocalSubalgebra R) {x y : K} (hx : x ∈ nonUnitsIn R) (hy : y ∈ nonUnitsIn R) :
    x + y ∈ nonUnitsIn R := by
  rw [← spanIn_nonUnitsIn hR]
  exact Submodule.add_mem _ (subset_span hx) (subset_span hy)

theorem neg_mem_nonUnitsIn {R : Subalgebra k K} (hR : IsLocalSubalgebra R) {y : K} (hy : y ∈ nonUnitsIn R) : -y ∈ nonUnitsIn R := by
  rw [← spanIn_nonUnitsIn hR]
  exact Submodule.neg_mem (span R (nonUnitsIn R)) (subset_span hy)

theorem isUnitIn_add_of_mem_nonUnitsIn {R : Subalgebra k K} (hR : IsLocalSubalgebra R) {x y : K} (hx : IsUnitIn R x) (hy : y ∈ nonUnitsIn R) :
    IsUnitIn R (x + y) := by
  by_contra h
  have h1 : x + y ∈ nonUnitsIn R := ⟨add_mem hx.1 hy.1, h⟩
  have h2 := add_mem_nonUnitsIn hR h1 (neg_mem_nonUnitsIn hR hy)
  rw [add_neg_cancel_right] at h2
  exact h2.2 hx

theorem isUnitIn_map {K' : Type u} [Field K'] [Algebra k K'] (j : K →ₐ[k] K') {R : Subalgebra k K} {x : K}
    (h : IsUnitIn R x) : IsUnitIn (R.map j) (j x) :=
  ⟨⟨x, h.1, rfl⟩, (map_ne_zero j).mpr h.2.1, ⟨x⁻¹, h.2.2, map_inv₀ j x⟩⟩

end

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ScaledDirectionTransfers
