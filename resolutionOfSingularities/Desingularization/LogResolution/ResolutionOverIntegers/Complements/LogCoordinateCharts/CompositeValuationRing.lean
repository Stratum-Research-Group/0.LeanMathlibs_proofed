import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.NormClosureStrictTransform
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.HomogeneousDecompositionNonUnits
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalVarieties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TorusGradingExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

variable {Λ : Type u} [CommRing Λ]

section
variable {KY HK M : Type u} [Field KY] [Algebra Λ KY] [FaithfulSMul Λ KY] [Field HK] [Algebra Λ HK]
  [Field M] [Algebra Λ M] {yη : Subalgebra Λ KY} (ρ : yη →ₐ[Λ] HK) {xη : Subalgebra Λ HK} (xρ : xη →ₐ[Λ] M)

def compositeValuationRing : Subalgebra Λ KY := (xη.comap ρ).map yη.val

theorem mem_compositeValuationRing {z : KY} : z ∈ compositeValuationRing ρ (xη := xη) ↔ ∃ hz : z ∈ yη, ρ ⟨z, hz⟩ ∈ xη := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.2, hw⟩
  · rintro ⟨hz, h⟩
    exact ⟨⟨z, hz⟩, h, rfl⟩

variable (hρ : ∀ x : yη, ρ x = 0 ↔ ¬ IsUnitIn yη (x : KY)) (hxρ : ∀ x : xη, xρ x = 0 ↔ ¬ IsUnitIn xη (x : HK))
include hρ hxρ

theorem isUnitIn_compositeValuationRing_of_ne_zero {z : KY} (hz : z ∈ yη) (hzx : ρ ⟨z, hz⟩ ∈ xη) (hne : xρ ⟨_, hzx⟩ ≠ 0) :
    IsUnitIn (compositeValuationRing ρ (xη := xη)) z := by
  have hu : IsUnitIn xη (ρ ⟨z, hz⟩) := by
    by_contra h
    exact hne ((hxρ _).2 h)
  have hρne : ρ ⟨z, hz⟩ ≠ 0 := hu.2.1
  have hzu : IsUnitIn yη z := by
    by_contra h
    exact hρne ((hρ _).2 h)
  have hinv : ρ ⟨z⁻¹, hzu.2.2⟩ = (ρ ⟨z, hz⟩)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul]
    have : (⟨z, hz⟩ : yη) * ⟨z⁻¹, hzu.2.2⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hzu.2.1)
    rw [this, map_one]
  refine ⟨(mem_compositeValuationRing ρ).2 ⟨hz, hzx⟩, hzu.2.1, (mem_compositeValuationRing ρ).2 ⟨hzu.2.2, ?_⟩⟩
  rw [hinv]
  exact hu.2.2

omit hρ in
theorem not_isUnitIn_compositeValuationRing_of_eq_zero {z : KY} (hz : z ∈ yη) (hzx : ρ ⟨z, hz⟩ ∈ xη) (h0 : xρ ⟨_, hzx⟩ = 0) :
    ¬ IsUnitIn (compositeValuationRing ρ (xη := xη)) z := by
  rintro ⟨-, hne, hinv⟩
  obtain ⟨hz', hzx'⟩ := (mem_compositeValuationRing ρ).1 hinv
  have e : (⟨ρ ⟨z, hz⟩, hzx⟩ : xη) * ⟨ρ ⟨z⁻¹, hz'⟩, hzx'⟩ = 1 := by
    apply Subtype.ext
    show ρ ⟨z, hz⟩ * ρ ⟨z⁻¹, hz'⟩ = 1
    rw [← map_mul]
    have : (⟨z, hz⟩ : yη) * ⟨z⁻¹, hz'⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hne)
    rw [this, map_one]
  have := congrArg xρ e
  rw [map_mul, map_one, h0, zero_mul] at this
  exact zero_ne_one this

theorem isLocalSubalgebra_compositeValuationRing : IsLocalSubalgebra (compositeValuationRing ρ (xη := xη)) := by
  intro z hz
  obtain ⟨hz1, hzx⟩ := (mem_compositeValuationRing ρ).1 hz
  by_cases h : xρ ⟨_, hzx⟩ = 0
  · right
    have h1 : (1 - z) ∈ yη := yη.sub_mem yη.one_mem hz1
    have e : ρ ⟨1 - z, h1⟩ = 1 - ρ ⟨z, hz1⟩ := by
      rw [show (⟨1 - z, h1⟩ : yη) = 1 - ⟨z, hz1⟩ from rfl, map_sub, map_one]
    have hx1 : ρ ⟨1 - z, h1⟩ ∈ xη := by
      rw [e]
      exact xη.sub_mem xη.one_mem hzx
    refine isUnitIn_compositeValuationRing_of_ne_zero ρ xρ hρ hxρ h1 hx1 ?_
    have : (⟨ρ ⟨1 - z, h1⟩, hx1⟩ : xη) = 1 - ⟨_, hzx⟩ :=
      Subtype.ext (by show ρ ⟨1 - z, h1⟩ = 1 - ρ ⟨z, hz1⟩; exact e)
    rw [this, map_sub, map_one, h, sub_zero]
    exact one_ne_zero
  · left
    exact isUnitIn_compositeValuationRing_of_ne_zero ρ xρ hρ hxρ hz1 hzx h

theorem le_of_forall_mem_compositeValuationRing (hb : ChartAxioms Λ) {Y : PointSpace Λ KY} (hY : IsNormalVariety Y) {eη RY : Subalgebra Λ KY} (he : eη ∈ Y)
    (hRY : RY ∈ Y)
    (hE : ∀ x ∈ eη, ∃ hx : x ∈ yη, ∃ hy : ρ ⟨x, hx⟩ ∈ xη, ¬ IsUnitIn eη x → xρ ⟨_, hy⟩ = 0)
    (hR : ∀ x ∈ RY, ∃ hx : x ∈ yη, ρ ⟨x, hx⟩ ∈ xη) : RY ≤ eη := by
  have hL := isLocalSubalgebra_compositeValuationRing ρ xρ hρ hxρ
  have hRY1 : RY ≤ compositeValuationRing ρ (xη := xη) := fun x hx => (mem_compositeValuationRing ρ).2 (hR x hx)
  obtain ⟨A, -, hRA, hAY⟩ := VarietyProperties.exists_chart_mem_spec_subset hY hRY
  have hAR : A ≤ RY := VarietyProperties.le_of_mem_spec hRA
  obtain ⟨R3, ⟨h3, hd3⟩, -⟩ := hb.centre hL (hAR.trans hRY1)
  have hde : Dominates (compositeValuationRing ρ (xη := xη)) eη := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨h1, h2, -⟩ := hE x hx
      exact (mem_compositeValuationRing ρ).2 ⟨h1, h2⟩
    · obtain ⟨h1, h2, h3⟩ := hE x hx.1
      exact ⟨(mem_compositeValuationRing ρ).2 ⟨h1, h2⟩, not_isUnitIn_compositeValuationRing_of_eq_zero ρ xρ hxρ h1 h2 (h3 hx.2)⟩
  have heq : eη = R3 := VarietyProperties.eq_of_dominates_common hb hY he (hAY h3) hL hde hd3
  rw [heq]
  intro x hx
  obtain ⟨-, hloc⟩ := hb.spec_iff.1 hRA
  obtain ⟨a, ha, b, hbA, hbu, rfl⟩ := hloc.2 x hx
  have hAR3 : A ≤ R3 := VarietyProperties.le_of_mem_spec h3
  have hb3 : IsUnitIn R3 b := by
    by_contra hn
    have h1 : b ∈ nonUnitsIn R3 := ⟨hAR3 hbA, hn⟩
    have h2 := hd3.2 h1
    exact h2.2 ⟨hRY1 hbu.1, hbu.2.1, hRY1 hbu.2.2⟩
  rw [div_eq_mul_inv]
  exact R3.mul_mem (hAR3 ha) hb3.2.2

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TorusGradingExtension
