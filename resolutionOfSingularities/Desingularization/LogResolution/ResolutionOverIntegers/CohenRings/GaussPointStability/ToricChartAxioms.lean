import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LocalToricStructure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.StarSubdivisionDescription
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.OpenLoci
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogSettingStrata
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts

universe u

section
variable (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ)

def ExistsLogRegularNeighborhood : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (π : IdealSheaf Λ K)
  (A R : Subalgebra Λ K) (S : Set K) (p : ℕ), p.Prime → ¬ IsUnit (p : Λ) → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → R ∈ spec A → S.Finite →
  IsGeneratedOn A π S → (∀ R' ∈ spec A, (p : K) ∈ π R') → (∀ R' ∈ spec A, ∀ i, algebraMap Λ K (t i) ∈ π R') → IsLogRegular π R →
  (IsPrincipalAt π R ∨ IsSncAt π R) →
  ∃ s ∈ A, IsUnitIn R s ∧ ∀ R' ∈ spec (away A s), (1 : K) ∉ π R' → IsLogRegular π R'

def IsLogRegularOfLogBlowupPoint : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (π : IdealSheaf Λ K)
  (A R S : Subalgebra Λ K) (p : ℕ), p.Prime → ¬ IsUnit (p : Λ) → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → R ∈ spec A →
  (∃ T : Set K, T.Finite ∧ IsGeneratedOn A π T) → (∀ R' ∈ spec A, (p : K) ∈ π R') →
  (∀ R' ∈ spec A, ∀ i, algebraMap Λ K (t i) ∈ π R') → (∀ R' ∈ spec A, IsLogRegular π R') →
  IsChartPoint S → (∀ f ∈ π R, f ∈ π S) → π S ⊆ spanIn S (π R) → IsPrincipalAt π R →
  ∀ (C : LogCoordinates R (π R)) (q : ℕ → Fin C.r → ℤ) (n : ℕ), (∀ i, q i ∈ C.Q) →
  S ∈ spec (normalization (Algebra.adjoin Λ ((R : Set K) ∪ (fun i => LocalToricChart.monomial C.e (q i - q 0)) '' Set.Iic n))) →
  IsLogRegular π S

def ContractMonomialSpanOfBlowup : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (X : PointSpace Λ K) (π₀ : IdealSheaf Λ K)
    (V : PointSpace Λ K) (J : IdealSheaf Λ K) (p : ℕ), p.Prime → ¬ IsUnit (p : Λ) → (∀ R ∈ X, (p : K) ∈ π₀ R) →
  (∀ R ∈ X, ∀ i, algebraMap Λ K (t i) ∈ π₀ R) →
  IsGoodOverBase X π₀ V → IsCoherentIdeal V J → (∀ R ∈ V, IsMonomialIdealAt (pullback X π₀) J R) →
  ∀ R ∈ V, (IsPrincipalAt (pullback X π₀) R ∨ IsSncAt (pullback X π₀) R) → ∀ R' ∈ normalizedBlowup V J, R ≤ R' → ∀ M ⊆ boundaryMonoid (pullback X π₀) R',
    {g | g ∈ R ∧ g ∈ spanIn R' M} = spanIn R ({g | g ∈ R ∧ g ∈ spanIn R' M} ∩ boundaryMonoid (pullback X π₀) R)

def ExistsToricChartAtPoint : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (π : IdealSheaf Λ K)
  (A R : Subalgebra Λ K) (p : ℕ), p.Prime → ¬ IsUnit (p : Λ) → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → R ∈ spec A →
  (∃ S : Set K, S.Finite ∧ IsGeneratedOn A π S) → (∀ R' ∈ spec A, (p : K) ∈ π R') →
  (∀ R' ∈ spec A, ∀ i, algebraMap Λ K (t i) ∈ π R') → (IsPrincipalAt π R ∨ IsSncAt π R) →
  (∀ R' ∈ spec A, IsLogRegular π R') →
  ∀ C : LogCoordinates R (π R), ∃ s ∈ A, IsUnitIn R s ∧ LocalToricChart.IsToricChart π (away A s) C.e C.Q

def ExistsFacePrime : Prop := ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (π : IdealSheaf Λ K)
  (A R : Subalgebra Λ K) (p : ℕ), p.Prime → ¬ IsUnit (p : Λ) → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → R ∈ spec A →
  (∃ S : Set K, S.Finite ∧ IsGeneratedOn A π S) → (∀ R' ∈ spec A, (p : K) ∈ π R') →
  (∀ R' ∈ spec A, ∀ i, algebraMap Λ K (t i) ∈ π R') → (IsPrincipalAt π R ∨ IsSncAt π R) →
  ∀ (C : LogCoordinates R (π R)) (F : AddSubmonoid (Fin C.r → ℤ)), F ≤ C.Q → (∀ a ∈ C.Q, ∀ b ∈ C.Q, a + b ∈ F → a ∈ F) →
  ∃ η ∈ spec R, (∀ a ∈ F, IsUnitIn η (LocalToricChart.monomial C.e a)) ∧
    ∀ R' ∈ spec R, ((∀ a ∈ C.Q, a ∉ F → ¬ IsUnitIn R' (LocalToricChart.monomial C.e a)) ↔ R' ≤ η)

end

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ]

def ExistsBasicOpenIsSncAtOfBoundaryQuotientIsRegular : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ExistsToricChartOfPrincipal Λ → ToricChartKrullDimEq.{u} → ToricChartBoundaryQuotientIsRegular.{u} → ExistsBasicOpenIsSncAt Λ t

def ExistsLogRegularNeighborhoodOfToricChartIsLogRegular : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ChartAxioms Λ → ExistsToricChartOfPrincipal Λ → ToricChartIsLogRegular Λ → ExistsLogRegularNeighborhood Λ t

def IsLogRegularOfLogBlowupPointOfToricChartBaseChange : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ChartAxioms Λ → ExistsToricChartOfPrincipal Λ → ToricChartIsLogRegular Λ → ToricChartBaseChange Λ → IsLogRegularOfLogBlowupPoint Λ t

def ExistsMinimalMonomialExpansionOfToricChartMonomial : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ChartAxioms Λ → ExistsToricChartOfPrincipal Λ → ToricChartMonomialProperties Λ → ExistsMinimalMonomialExpansion Λ t

def ExistsToricChartAtPointOfToricChartIsLogRegular : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ChartAxioms Λ → ExistsToricChartOfPrincipal Λ → ToricChartIsLogRegular Λ → ExistsToricChartAtPoint Λ t

def ExistsFacePrimeOfToricChartMonomial : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ChartAxioms Λ → ExistsToricChartOfPrincipal Λ → ToricChartMonomialProperties Λ → ExistsFacePrime Λ t

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood
