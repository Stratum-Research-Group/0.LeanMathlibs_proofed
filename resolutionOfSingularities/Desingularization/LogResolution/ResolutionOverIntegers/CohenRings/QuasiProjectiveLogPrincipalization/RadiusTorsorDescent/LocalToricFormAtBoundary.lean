import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.LocalToricForm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionLocalChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

def CubeChartIsLocalToricFormAtBoundary (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (R : Subalgebra Λ K) (g : K) (c₀ p : ℕ),
    p.Prime → ¬ IsUnit (p : Λ) → IsChartPoint R → g ∈ R → (p : K) ∈ spanIn R {g} →
    (∀ i, algebraMap Λ K (t i) ∈ spanIn R {g}) → 0 < c₀ → Nonempty (LogCoordinates R (spanIn R {g})) → ¬ IsUnitIn R g →
    ∀ (K' : Type u) [Field K'] [Algebra K K'] [Algebra Λ K'] [IsScalarTower Λ K K'] (μ : K'),
    Transcendental K μ → IntermediateField.adjoin K {μ} = ⊤ →
    ∀ R' ∈ spec (toricExtensionLocalChart R g c₀ μ), Dominates (comapBase R') R →
    ∀ (π₀ : IdealSheaf Λ K), π₀ R = spanIn R {g} → ∀ (π' : IdealSheaf Λ K'), π' R' = spanIn R' {algebraMap K K' g} →
      IsChartPoint R' ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm.IsLocalToricForm (R.map (IsScalarTower.toAlgHom Λ K K'))
        ((IsScalarTower.toAlgHom Λ K K') '' boundaryMonoid π₀ R ∪ {μ}) π' R'

def RadiusTorsorChartIsLocalToricFormAtBoundary (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (A R : Subalgebra Λ K), R ∈ spec A → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A →
    ∀ (g : K) (p : ℕ), p.Prime → ¬ IsUnit (p : Λ) → g ∈ R → (p : K) ∈ spanIn R {g} →
    (∀ i, algebraMap Λ K (t i) ∈ spanIn R {g}) → Nonempty (LogCoordinates R (spanIn R {g})) → ¬ IsUnitIn R g →
    ∀ (m₁ m₂ : K), m₁ ∈ R → m₁ ≠ 0 → spanIn R {g} ⊆ radicalIn R {m₁} → m₂ ∈ R → m₂ ≠ 0 → spanIn R {g} ⊆ radicalIn R {m₂} →
    ∀ (r : ℕ), 0 < r →
    ∀ (K' : Type u) [Field K'] [Algebra K K'] [Algebra Λ K'] [IsScalarTower Λ K K'] (T : K'),
    Transcendental K T → IntermediateField.adjoin K {T} = ⊤ →
    ∀ R' ∈ spec (radiusTorsorChart A m₁ m₂ r T), Dominates (comapBase R') R →
    ∀ (πR : IdealSheaf Λ K), πR R = spanIn R {g} → ∀ (π' : IdealSheaf Λ K'), π' R' = spanIn R' {algebraMap K K' g} →
      Nonempty (LogCoordinates R' (spanIn R' {algebraMap K K' g})) ∧ IsChartPoint R' ∧
      Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm.IsLocalToricForm (R.map (IsScalarTower.toAlgHom Λ K K')) (algebraMap K K' '' boundaryMonoid πR R ∪ {T}) π' R'

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm
