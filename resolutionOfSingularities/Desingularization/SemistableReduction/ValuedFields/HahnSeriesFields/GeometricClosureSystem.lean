import Mathlib
namespace Desingularization.SemistableReduction.RegularModels.GeometricFields

def IsSphericallyComplete (F : Type*) [PseudoMetricSpace F] : Prop :=
  ∀ S : Set (F × ℝ), S.Nonempty →
    (∀ a ∈ S, ∀ b ∈ S, (Metric.closedBall a.1 a.2 ∩ Metric.closedBall b.1 b.2).Nonempty) →
    (⋂ a ∈ S, Metric.closedBall a.1 a.2).Nonempty

universe u v w

def DenseOrbitProperty : Prop :=
  ∀ (F : Type u) [NormedField F] [IsUltrametricDist F] [IsAlgClosed F], IsSphericallyComplete F →
  ∀ (L : Subfield F) (σ : L →+* F), (∀ x : L, x ≠ 0 → ‖σ x - x‖ < ‖(x : F)‖) →
    ∃ ρ : F ≃+* F, (∀ x : F, x ≠ 0 → ‖ρ x - x‖ < ‖x‖) ∧ ∀ x : L, ρ x = σ x

end Desingularization.SemistableReduction.RegularModels.GeometricFields
