import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.DivisorialChartProperties
open scoped BigOperators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts

def UnitLocusPointsRegular (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m₀ : ℕ) (sb : Fin ee → Λ)
    (t : Fin m₀ → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K], ∀ (π : IdealSheaf Λ K) {m : ℕ} (D : Fin m → Set (Subalgebra Λ K)) (V : PointSpace Λ K) (A : Subalgebra Λ K)
    {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α β : Fin r → ℤ),
  ¬ IsUnit (p : Λ) → IsNormalVariety V → spec A ⊆ V → ToricAdicChart p A Q e α β →
  IsBoundaryCompatibleChart π D A e α β → (∀ R ∈ spec A, IsUnitIn R (unitMonomial e α) → IsSncWithDivisors π D R) →
  ∀ R ∈ spec A, unitMonomial e α ∈ nonUnitsIn R → IsCentredShrunk R A Q e →
  ∀ u ∈ spec A, R ≤ u → IsUnitIn u (unitMonomial e α) →
    ∃ (n : ℕ) (t : Fin n → Fin r → ℤ), IsFreeModuloUnits u Q e t ∧ IsRegularLocalRing u ∧
      radicalIn u (boundaryIdealWithDivisors π D u) = radicalIn u {unitMonomial e (∑ i, t i)}

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
