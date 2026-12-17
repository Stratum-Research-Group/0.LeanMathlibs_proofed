import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogSettingStrata
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.StarSubdivision
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def IsGoodLogSettingWithParameters {m : ℕ} (t : Fin m → k) (X : PointSpace k K) (π₀ : IdealSheaf k K) (V : PointSpace k K) : Prop :=
  IsGoodLogSetting X π₀ V ∧ ∀ R ∈ X, ∀ i, algebraMap k K (t i) ∈ π₀ R
end

variable (k : Type u) [CommRing k]

def StarSubdivisionDescription {m : ℕ} (t : Fin m → k) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (X : PointSpace k K) (π₀ : IdealSheaf k K) (V : PointSpace k K),
  IsGoodLogSettingWithParameters t X π₀ V → ∀ η ∈ V, IsStratum (pullback X π₀) η → ∀ w : components V (pullback X π₀) η → ℚ, (∀ ξ, 0 < w ξ) →
  (∀ m ∈ boundaryMonoid (pullback X π₀) η, ∃ z : ℤ, weightedOrderSum V (pullback X π₀) η w m = z) → 2 ≤ (components V (pullback X π₀) η).ncard →
  ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, 0 < N → N₀ ∣ N →
    IsCoherentIdeal V (starIdeal V (pullback X π₀) η w N) ∧ (∀ R ∈ V, IsMonomialIdealAt (pullback X π₀) (starIdeal V (pullback X π₀) η w N) R) ∧
    ∀ R ∈ V, R ≤ η → ∀ R' ∈ normalizedBlowup V (starIdeal V (pullback X π₀) η w N), Dominates R' R →
      IsLogRegular (pullback X π₀) R' ∧
      (∀ m' ∈ boundaryMonoid (pullback X π₀) R', ∃ m₁ ∈ boundaryMonoid (pullback X π₀) R, ∃ m₂ ∈ boundaryMonoid (pullback X π₀) R, IsUnitIn R' (m' * m₂ / m₁)) ∧
      ∃ ρ ∈ V, R ≤ ρ ∧ R' ≤ ρ ∧ ¬ ρ ≤ η ∧ IsStratum (pullback X π₀) ρ ∧
        ¬ (components V (pullback X π₀) η ⊆ components V (pullback X π₀) ρ) ∧
        ∃ (ξ' : Subalgebra k K) (c : ℕ), 0 < c ∧ ξ' ∉ V ∧
          components (normalizedBlowup V (starIdeal V (pullback X π₀) η w N)) (pullback X π₀) R' = insert ξ' (components V (pullback X π₀) ρ) ∧
          ∀ m ∈ boundaryMonoid (pullback X π₀) R, (c : ℚ) * (ord (pullback X π₀) ξ' m : ℚ) = weightedOrderSum V (pullback X π₀) η w m

def HasToricLogCharts {m : ℕ} (t : Fin m → k) (T : EtaleChartStructure k) : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K]
  (π : IdealSheaf k K) (A R : Subalgebra k K), IsNormalAffineChart A → R ∈ spec A → (∃ S : Set K, S.Finite ∧ IsGeneratedOn A π S) →
  (∃ p : ℕ, p.Prime ∧ ¬ IsUnit (p : k) ∧ ∀ R' ∈ spec A, (p : K) ∈ π R') → (∀ R' ∈ spec A, ∀ i, algebraMap k K (t i) ∈ π R') →
  (IsPrincipalAt π R ∨ IsSncAt π R) → (1 : K) ∉ π R →
  ∀ C : LogCoordinates R (π R), ∃ s ∈ A, IsUnitIn R s ∧ ∃ (d : ℕ) (W : Fin d → K) (a₀ : Fin C.r → ℤ),
    IsToricLogChart T π (away A s) C.e C.Q C.y W a₀

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.StarSubdivision
