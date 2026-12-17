import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.GenericAndBasePoints
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.DominatingLocalSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {k M : Type u} [CommRing k] [Field M] [Algebra k M]

theorem isUnitIn_mul {R : Subalgebra k M} {a b : M} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_one (R : Subalgebra k M) : IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by simp⟩

def fractionsWithUnitDenominator (B R : Subalgebra k M) : Subalgebra k M where
  carrier := {x | ∃ a ∈ B, ∃ b ∈ B, IsUnitIn R b ∧ x = a / b}
  mul_mem' := by
    rintro _ _ ⟨a₁, ha₁, b₁, hb₁, hu₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, hu₂, rfl⟩
    exact ⟨a₁ * a₂, B.mul_mem ha₁ ha₂, b₁ * b₂, B.mul_mem hb₁ hb₂, isUnitIn_mul hu₁ hu₂, by rw [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨a₁, ha₁, b₁, hb₁, hu₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, hu₂, rfl⟩
    refine ⟨a₁ * b₂ + b₁ * a₂, B.add_mem (B.mul_mem ha₁ hb₂) (B.mul_mem hb₁ ha₂), b₁ * b₂, B.mul_mem hb₁ hb₂,
      isUnitIn_mul hu₁ hu₂, ?_⟩
    rw [div_add_div _ _ hu₁.2.1 hu₂.2.1]
  algebraMap_mem' r := ⟨algebraMap k M r, B.algebraMap_mem r, 1, B.one_mem, isUnitIn_one R, by rw [div_one]⟩

theorem mem_localizedSubalgebra_of_mem {B R : Subalgebra k M} {x : M} (hx : x ∈ B) : x ∈ fractionsWithUnitDenominator B R :=
  ⟨x, hx, 1, B.one_mem, isUnitIn_one R, by rw [div_one]⟩

theorem mul_inv_mem_localizedSubalgebra {B R : Subalgebra k M} {a b : M} (ha : a ∈ fractionsWithUnitDenominator B R) (hb : b ∈ fractionsWithUnitDenominator B R)
    (hu : IsUnitIn R b) : a * b⁻¹ ∈ fractionsWithUnitDenominator B R := by
  obtain ⟨a₁, ha₁, b₁, hb₁, hu₁, rfl⟩ := ha
  obtain ⟨a₂, ha₂, b₂, hb₂, hu₂, rfl⟩ := hb
  have ha₂0 : a₂ ≠ 0 := fun h => hu.2.1 (by rw [h, zero_div])
  have ha₂u : IsUnitIn R a₂ := by
    have e : a₂ = a₂ / b₂ * b₂ := by rw [div_mul_cancel₀ _ hu₂.2.1]
    rw [e]; exact isUnitIn_mul hu hu₂
  refine ⟨a₁ * b₂, B.mul_mem ha₁ hb₂, b₁ * a₂, B.mul_mem hb₁ ha₂, isUnitIn_mul hu₁ ha₂u, ?_⟩
  field_simp

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.DominatingLocalSubalgebra
