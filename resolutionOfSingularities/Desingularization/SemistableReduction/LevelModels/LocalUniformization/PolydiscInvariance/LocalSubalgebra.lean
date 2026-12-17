import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CoordinateDirections
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.HomogeneousShiftDictionary
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Submodule
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isUnitIn_coe_iff {R : Subalgebra vk.integer K} (x : R) : IsUnitIn R (x : K) ↔ IsUnit x := by
  constructor
  · intro h
    exact IsUnit.of_mul_eq_one ⟨_, h.2.2⟩ (Subtype.ext (mul_inv_cancel₀ h.2.1))
  · rintro ⟨u, rfl⟩
    have e : ((u : R) : K) * ((u⁻¹ : Rˣ) : R) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
    have hne : ((u : R) : K) ≠ 0 := left_ne_zero_of_mul_eq_one e
    refine ⟨(u : R).2, hne, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right e]; exact ((u⁻¹ : Rˣ) : R).2

theorem isLocalRing_of_isLocalSubalgebra {R : Subalgebra vk.integer K} : IsLocalSubalgebra R → IsLocalRing R := by
  intro h
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  rcases h a a.2 with h | h
  · exact Or.inl ((isUnitIn_coe_iff a).1 h)
  · exact Or.inr ((isUnitIn_coe_iff (1 - a)).1 (by simpa using h))

theorem span_nonunitsIn {R : Subalgebra vk.integer K} (hR : IsLocalSubalgebra R) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (nonunitsIn R) = nonunitsIn R := by
  have := isLocalRing_of_isLocalSubalgebra hR
  apply Set.Subset.antisymm _ (subset_span (R := R))
  intro x hx
  change x ∈ Submodule.span R (nonunitsIn R) at hx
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

theorem span_singleton_one (R : Subalgebra vk.integer K) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {(1:K)} = (R : Set K) := by
  ext x
  simp only [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
    exact a.2
  · intro hx
    exact ⟨⟨x, hx⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩

theorem add_mem_nonunitsIn {R : Subalgebra vk.integer K} (hR : IsLocalSubalgebra R) {x y : K} (hx : x ∈ nonunitsIn R) (hy : y ∈ nonunitsIn R) :
    x + y ∈ nonunitsIn R := by
  rw [← span_nonunitsIn hR]
  exact Submodule.add_mem _ (subset_span hx) (subset_span hy)

theorem neg_mem_nonunitsIn {R : Subalgebra vk.integer K} (hR : IsLocalSubalgebra R) {y : K} (hy : y ∈ nonunitsIn R) : -y ∈ nonunitsIn R := by
  rw [← span_nonunitsIn hR]
  have := Submodule.neg_mem (Submodule.span R (nonunitsIn R)) (subset_span hy)
  exact this

theorem isUnitIn_add_of_mem_nonunitsIn {R : Subalgebra vk.integer K} (hR : IsLocalSubalgebra R) {x y : K} (hx : IsUnitIn R x) (hy : y ∈ nonunitsIn R) :
    IsUnitIn R (x + y) := by
  by_contra h
  have h1 : x + y ∈ nonunitsIn R := ⟨add_mem hx.1 hy.1, h⟩
  have h2 := add_mem_nonunitsIn hR h1 (neg_mem_nonunitsIn hR hy)
  rw [add_neg_cancel_right] at h2
  exact h2.2 hx

theorem isUnitIn_map {K' : Type u} [Field K'] [Algebra k K'] (j : K →ₐ[k] K') {R : Subalgebra vk.integer K} {x : K}
    (h : IsUnitIn R x) : IsUnitIn (R.map j) (j x) :=
  ⟨⟨x, h.1, rfl⟩, (map_ne_zero j).mpr h.2.1, ⟨x⁻¹, h.2.2, map_inv₀ j x⟩⟩

end

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.HomogeneousShiftDictionary
