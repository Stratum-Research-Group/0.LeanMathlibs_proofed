import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ExtendedChartRing
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LinearSectionFace
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ExposedFaces
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitMonomial

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization

universe u

section

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isUnitIn_coe_iff {R : Subalgebra k K} (x : R) : IsUnitIn R (x : K) ↔ IsUnit x := by
  constructor
  · rintro ⟨-, h0, hi⟩
    exact IsUnit.of_mul_eq_one (⟨_, hi⟩ : R) (Subtype.ext (mul_inv_cancel₀ h0))
  · rintro ⟨u, rfl⟩
    have e : ((u : R) : K) * ((u⁻¹ : Rˣ) : R) = 1 := by
      exact_mod_cast congrArg Subtype.val u.mul_inv
    refine ⟨(u : R).2, left_ne_zero_of_mul_eq_one e, ?_⟩
    rw [inv_eq_of_mul_eq_one_right e]
    exact ((u⁻¹ : Rˣ) : R).2

theorem isUnitIn_div {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {a b : A} (ha : a ∉ p)
    (hb : b ∉ p) : IsUnitIn (localizationAt A p) ((a : K) / b) :=
  ⟨(mem_localizationAt_iff hp).2 ⟨a, b, hb, rfl⟩, div_ne_zero (coe_ne_zero_of_notMem ha) (coe_ne_zero_of_notMem hb),
    (mem_localizationAt_iff hp).2 ⟨b, a, ha, by rw [inv_div]⟩⟩

theorem isLocalRing_localizationAt {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) :
    IsLocalRing (localizationAt A p) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  obtain ⟨a, b, hb, e⟩ := (mem_localizationAt_iff hp).1 x.2
  by_cases ha : a ∈ p
  · right
    have hba : b - a ∉ p := fun h => hb (by simpa using p.add_mem h ha)
    have := isUnitIn_div hp hba hb
    rw [show (((b - a : A) : K) / b) = 1 - (x : K) by
      rw [e]; push_cast; rw [sub_div, div_self (coe_ne_zero_of_notMem hb)]] at this
    exact (isUnitIn_coe_iff (1 - x)).1 (by push_cast; exact this)
  · left
    have := isUnitIn_div hp ha hb
    rw [← e] at this
    exact (isUnitIn_coe_iff x).1 this

theorem isUnitIn_localizationAt_iff {B : Subalgebra k K} {P : Ideal B} (hP : P.IsPrime) (b : B) :
    IsUnitIn (localizationAt B P) (b : K) ↔ b ∉ P := by
  constructor
  · rintro ⟨-, hb0, hinv⟩ hbP
    obtain ⟨a, c, hc, hac⟩ := (mem_localizationAt_iff hP).1 hinv
    have hc0 := coe_ne_zero_of_notMem hc
    have h1 : ((b * a : B) : K) = (c : K) := by
      push_cast
      have : (b : K) * (b : K)⁻¹ = 1 := mul_inv_cancel₀ hb0
      rw [hac, mul_div_assoc'] at this
      rw [div_eq_one_iff_eq hc0] at this
      exact this
    have h2 : b * a = c := Subtype.ext h1
    exact hc (h2 ▸ P.mul_mem_right a hbP)
  · intro hb
    exact ⟨le_localizationAt B P b.2, coe_ne_zero_of_notMem hb, inv_mem_localizationAt b hb⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitMonomial
