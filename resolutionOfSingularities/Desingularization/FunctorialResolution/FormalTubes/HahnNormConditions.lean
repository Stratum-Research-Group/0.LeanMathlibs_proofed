import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
universe u

namespace Desingularization.FunctorialResolution.FormalTubes

def HahnNormProperties : Prop :=
  ∀ (κ : Type u) [Field κ],
    (∀ x y : HahnRing κ, hahnNorm (x * y) = hahnNorm x * hahnNorm y) ∧
    (∀ x y : HahnRing κ, hahnNorm (x + y) ≤ max (hahnNorm x) (hahnNorm y)) ∧
    (∀ x : HahnRing κ, 0 ≤ hahnNorm x ∧ hahnNorm x ≤ 1) ∧ hahnNorm (1 : HahnRing κ) = 1 ∧
    (∀ x : HahnRing κ, hahnNorm (-x) = hahnNorm x) ∧ (∀ x : HahnRing κ, hahnNorm x = 0 ↔ x = 0) ∧
    (∀ x y : HahnRing κ, y ≠ 0 → (y ∣ x ↔ hahnNorm x ≤ hahnNorm y)) ∧
    (∀ x : HahnRing κ, IsUnit x ↔ hahnNorm x = 1) ∧
    (∀ x y : HahnRing κ, residue (x * y) = residue x * residue y ∧ residue (x + y) = residue x + residue y) ∧ residue (1 : HahnRing κ) = 1 ∧
    (∀ x : HahnRing κ, residue x = 0 ↔ hahnNorm x < 1) ∧
    ∀ t : HahnRing κ, t ≠ 0 → hahnNorm t < 1 → IsAdicCompleteNonZeroDivisor (HahnRing κ) t

end Desingularization.FunctorialResolution.FormalTubes
