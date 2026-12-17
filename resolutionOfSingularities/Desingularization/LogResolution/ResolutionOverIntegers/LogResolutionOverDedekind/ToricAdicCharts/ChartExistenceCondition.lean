import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.DivisorialChartProperties
open scoped BigOperators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts

def ExistsChart (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m₀ : ℕ) (sb : Fin ee → Λ)
    (t : Fin m₀ → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K], ∀ (π : IdealSheaf Λ K) {m : ℕ} (D : Fin m → Set (Subalgebra Λ K)) (A R : Subalgebra Λ K) (Sg : Set K),
  ¬ IsUnit (p : Λ) → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → R ∈ spec A → Sg.Finite → IsGeneratedOn A π Sg →
  (∀ R' ∈ spec A, (p : K) ∈ π R') → (∀ R' ∈ spec A, ∀ i, algebraMap Λ K (t i) ∈ π R') →
  (1 : K) ∉ π R → IsLogRegularWithDivisorsPrincipal π D R →
  (∀ i, (D i).Finite) → (∀ i, ∀ O ∈ D i, IsDVRSubalgebra O) →
  ∀ C : LogCoordinates R (boundaryIdealWithDivisors π D R), ∃ s ∈ A, IsUnitIn R s ∧ ∃ α β : Fin C.r → ℤ,
    Nonempty (ToricAdicChart p (away A s) C.Q C.e α β) ∧ IsBoundaryCompatibleChart π D (away A s) C.e α β ∧ unitMonomial C.e α ∈ nonUnitsIn R

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
