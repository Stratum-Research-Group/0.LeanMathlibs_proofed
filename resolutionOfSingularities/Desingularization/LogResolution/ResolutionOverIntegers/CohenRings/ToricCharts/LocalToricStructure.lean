import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogBlowupProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.OpenLoci
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogSettingStrata
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionLocalChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution

universe u

def IsLogBlowupTransOfGoodOverBase (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (X : PointSpace Λ K) (π₀ : IdealSheaf Λ K)
    (V V₁ V₂ : PointSpace Λ K) (p : ℕ), p.Prime → ¬ IsUnit (p : Λ) → (∀ R ∈ X, (p : K) ∈ π₀ R) → (∀ R ∈ X, ∀ i, algebraMap Λ K (t i) ∈ π₀ R) →
  IsGoodOverBase X π₀ V → (∀ R ∈ V, (IsPrincipalAt (pullback X π₀) R ∨ IsSncAt (pullback X π₀) R)) →
  IsLogBlowup (pullback X π₀) V V₁ → IsLogBlowup (pullback X π₀) V₁ V₂ → IsLogBlowup (pullback X π₀) V V₂

def ExistsMinimalMonomialExpansion (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (X : PointSpace Λ K) (π₀ : IdealSheaf Λ K)
    (V : PointSpace Λ K) (p : ℕ), p.Prime → ¬ IsUnit (p : Λ) → (∀ R ∈ X, (p : K) ∈ π₀ R) → (∀ R ∈ X, ∀ i, algebraMap Λ K (t i) ∈ π₀ R) →
  IsGoodOverBase X π₀ V → ∀ R ∈ V, (IsPrincipalAt (pullback X π₀) R ∨ IsSncAt (pullback X π₀) R) →
    ∀ f ∈ R, ∃ T : Set K, T.Finite ∧ T ⊆ boundaryMonoid (pullback X π₀) R ∧ f ∈ spanIn R T ∧
      ∀ M ⊆ boundaryMonoid (pullback X π₀) R, f ∈ spanIn R M → T ⊆ spanIn R M

def ExistsPersistentMinimalExpansion (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (X : PointSpace Λ K) (π₀ : IdealSheaf Λ K)
    (V : PointSpace Λ K) (J : IdealSheaf Λ K) (p : ℕ), p.Prime → ¬ IsUnit (p : Λ) → (∀ R ∈ X, (p : K) ∈ π₀ R) → (∀ R ∈ X, ∀ i, algebraMap Λ K (t i) ∈ π₀ R) →
  IsGoodOverBase X π₀ V → IsCoherentIdeal V J → (∀ R ∈ V, IsMonomialIdealAt (pullback X π₀) J R) →
  ∀ R ∈ V, (IsPrincipalAt (pullback X π₀) R ∨ IsSncAt (pullback X π₀) R) → ∀ f ∈ R, ∃ T : Set K, T.Finite ∧ T ⊆ boundaryMonoid (pullback X π₀) R ∧ f ∈ spanIn R T ∧
    ∀ R' ∈ normalizedBlowup V J, R ≤ R' → ∀ M ⊆ boundaryMonoid (pullback X π₀) R', f ∈ spanIn R' M → T ⊆ spanIn R' M

def MinimalExpansionPersists (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (X : PointSpace Λ K) (π₀ : IdealSheaf Λ K)
    (V : PointSpace Λ K) (J : IdealSheaf Λ K) (p : ℕ), p.Prime → ¬ IsUnit (p : Λ) → (∀ R ∈ X, (p : K) ∈ π₀ R) → (∀ R ∈ X, ∀ i, algebraMap Λ K (t i) ∈ π₀ R) →
  IsGoodOverBase X π₀ V → IsCoherentIdeal V J → (∀ R ∈ V, IsMonomialIdealAt (pullback X π₀) J R) →
  ∀ R ∈ V, (IsPrincipalAt (pullback X π₀) R ∨ IsSncAt (pullback X π₀) R) → ∀ f ∈ R, ∀ T : Set K, T.Finite → T ⊆ boundaryMonoid (pullback X π₀) R → f ∈ spanIn R T →
    (∀ M ⊆ boundaryMonoid (pullback X π₀) R, f ∈ spanIn R M → T ⊆ spanIn R M) →
    ∀ R' ∈ normalizedBlowup V J, R ≤ R' → ∀ M ⊆ boundaryMonoid (pullback X π₀) R', f ∈ spanIn R' M → T ⊆ spanIn R' M

def ExistsBasicOpenIsSncAt (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (π : IdealSheaf Λ K)
    (A R : Subalgebra Λ K) (S : Set K) (p : ℕ), p.Prime → ¬ IsUnit (p : Λ) → IsNormalAffineChart A → R ∈ spec A → S.Finite →
  IsGeneratedOn A π S → (∀ R' ∈ spec A, (p : K) ∈ π R') → (∀ R' ∈ spec A, ∀ i, algebraMap Λ K (t i) ∈ π R') → IsSncAt π R →
  ∃ s ∈ A, IsUnitIn R s ∧ ∀ R' ∈ spec (away A s), (1 : K) ∉ π R' → IsSncAt π R'

def ToricExtensionLocalChartIsLogRegular (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (R : Subalgebra Λ K) (g : K)
  (c₀ : ℕ) (p : ℕ), p.Prime → ¬ IsUnit (p : Λ) → IsChartPoint R → g ∈ R → (p : K) ∈ spanIn R {g} →
  (∀ i, algebraMap Λ K (t i) ∈ spanIn R {g}) → 0 < c₀ →
  Nonempty (LogCoordinates R (spanIn R {g})) →
  ∀ (K' : Type u) [Field K'] [Algebra K K'] [Algebra Λ K'] [IsScalarTower Λ K K'] (μ : K'),
  Transcendental K μ → IntermediateField.adjoin K {μ} = ⊤ →
  ∀ R' ∈ spec (toricExtensionLocalChart R g c₀ μ), Dominates (comapBase R') R → Nonempty (LogCoordinates R' (spanIn R' {algebraMap K K' g}))

structure LocalToricStructure (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : Prop where
  ordF : ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (π : IdealSheaf Λ K) (ξ : Subalgebra Λ K), IsChartPoint ξ → IsBoundaryComponent π ξ →
    (∀ m ∈ boundaryMonoid π ξ, ∀ m' ∈ boundaryMonoid π ξ, ord π ξ (m * m') = ord π ξ m + ord π ξ m' ∧
      ord π ξ (m / m') = ord π ξ m - ord π ξ m' ∧ 0 ≤ ord π ξ m ∧ (ord π ξ m = 0 ↔ IsUnitIn ξ m)) ∧
    ∀ u, IsUnitIn ξ u → ∀ x, ord π ξ (u * x) = ord π ξ x
  fin : ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (X : PointSpace Λ K) (π₀ : IdealSheaf Λ K) (V : PointSpace Λ K), IsGoodLogSetting X π₀ V → (∀ R ∈ X, ∀ i, algebraMap Λ K (t i) ∈ π₀ R) →
    ∀ R ∈ V, (components V (pullback X π₀) R).Finite
  div : ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (X : PointSpace Λ K) (π₀ : IdealSheaf Λ K) (V : PointSpace Λ K), IsGoodLogSetting X π₀ V → (∀ R ∈ X, ∀ i, algebraMap Λ K (t i) ∈ π₀ R) →
    ∀ R ∈ V, ∀ m ∈ boundaryMonoid (pullback X π₀) R, ∀ m' ∈ boundaryMonoid (pullback X π₀) R,
      (m' / m ∈ R ↔ ∀ ξ ∈ components V (pullback X π₀) R, ord (pullback X π₀) ξ m ≤ ord (pullback X π₀) ξ m')
  gen : ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (X : PointSpace Λ K) (π₀ : IdealSheaf Λ K) (V : PointSpace Λ K), IsGoodLogSetting X π₀ V → (∀ R ∈ X, ∀ i, algebraMap Λ K (t i) ∈ π₀ R) →
    ∀ R ∈ V, ∀ R' ∈ V, R ≤ R' →
      (∃ m ∈ boundaryMonoid (pullback X π₀) R, IsUnitIn R' m ∧ ∀ ξ ∈ components V (pullback X π₀) R, (R' ≤ ξ ↔ ord (pullback X π₀) ξ m = 0)) ∧
      ∀ m' ∈ boundaryMonoid (pullback X π₀) R', ∃ m ∈ boundaryMonoid (pullback X π₀) R, IsUnitIn R' (m' / m)
  face : ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (X : PointSpace Λ K) (π₀ : IdealSheaf Λ K) (V : PointSpace Λ K), IsGoodLogSetting X π₀ V → (∀ R ∈ X, ∀ i, algebraMap Λ K (t i) ∈ π₀ R) →
    ∀ R ∈ V, ∀ m ∈ boundaryMonoid (pullback X π₀) R, ∃ η ∈ V, R ≤ η ∧ IsStratum (pullback X π₀) η ∧ IsUnitIn η m ∧
      ∀ ξ ∈ components V (pullback X π₀) R, (η ≤ ξ ↔ ord (pullback X π₀) ξ m = 0)
  uniq : ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (X : PointSpace Λ K) (π₀ : IdealSheaf Λ K) (V : PointSpace Λ K), IsGoodLogSetting X π₀ V → (∀ R ∈ X, ∀ i, algebraMap Λ K (t i) ∈ π₀ R) →
    ∀ R ∈ V, ∀ η ∈ V, ∀ η' ∈ V, R ≤ η → R ≤ η' → IsStratum (pullback X π₀) η → IsStratum (pullback X π₀) η' →
      components V (pullback X π₀) η = components V (pullback X π₀) η' → η = η'
  strata : ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (X : PointSpace Λ K) (π₀ : IdealSheaf Λ K) (V : PointSpace Λ K), IsGoodLogSetting X π₀ V → (∀ R ∈ X, ∀ i, algebraMap Λ K (t i) ∈ π₀ R) →
    (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.strata V (pullback X π₀)).Finite
  snc : ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (X : PointSpace Λ K) (π₀ : IdealSheaf Λ K) (V : PointSpace Λ K), IsGoodLogSetting X π₀ V → (∀ R ∈ X, ∀ i, algebraMap Λ K (t i) ∈ π₀ R) →
    ∀ R ∈ V, (IsSncAt (pullback X π₀) R ↔ monomialLattice V (pullback X π₀) R = ⊤)
  prim : ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (X : PointSpace Λ K) (π₀ : IdealSheaf Λ K) (V : PointSpace Λ K), IsGoodLogSetting X π₀ V → (∀ R ∈ X, ∀ i, algebraMap Λ K (t i) ∈ π₀ R) →
    ∀ R ∈ V, ∀ ξ : components V (pullback X π₀) R, ∃ l ∈ monomialLattice V (pullback X π₀) R, l ξ = 1
  isGoodLogSetting_normalizedBlowup : ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (X : PointSpace Λ K) (π₀ : IdealSheaf Λ K) (V : PointSpace Λ K) (J : IdealSheaf Λ K),
    IsGoodLogSetting X π₀ V → (∀ R ∈ X, ∀ i, algebraMap Λ K (t i) ∈ π₀ R) → IsCoherentIdeal V J → (∀ R ∈ V, IsMonomialIdealAt (pullback X π₀) J R) →
    (∀ R ∈ V, (1 : K) ∈ J R ∨ IsPrincipalAt (pullback X π₀) R) → IsGoodLogSetting X π₀ (normalizedBlowup V J)

def ToricResolutionOfGoodLogSetting (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (X : PointSpace Λ K) (π₀ : IdealSheaf Λ K) (V : PointSpace Λ K),
  IsGoodLogSetting X π₀ V → (∀ R ∈ X, ∀ i, algebraMap Λ K (t i) ∈ π₀ R) → ∃ V', IsLogBlowup (pullback X π₀) V V' ∧ (∀ R ∈ V', IsSncAt (pullback X π₀) R) ∧
    ∀ R ∈ V, IsSncAt (pullback X π₀) R → R ∈ V'

def IsLogBlowupTransOfGoodLogSetting (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (X : PointSpace Λ K) (π₀ : IdealSheaf Λ K)
    (V V₁ V₂ : PointSpace Λ K),
  IsGoodLogSetting X π₀ V → (∀ R ∈ X, ∀ i, algebraMap Λ K (t i) ∈ π₀ R) →
  IsLogBlowup (pullback X π₀) V V₁ → IsLogBlowup (pullback X π₀) V₁ V₂ → IsLogBlowup (pullback X π₀) V V₂

def ToricPrincipalizationOfSncGoodLogSetting (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (X : PointSpace Λ K) (π₀ : IdealSheaf Λ K)
    (V : PointSpace Λ K) (Js : List (IdealSheaf Λ K)), IsGoodLogSetting X π₀ V → (∀ R ∈ X, ∀ i, algebraMap Λ K (t i) ∈ π₀ R) → (∀ R ∈ V, IsSncAt (pullback X π₀) R) →
  (∀ J ∈ Js, IsCoherentIdeal V J ∧ ∀ R ∈ V, IsMonomialIdealAt (pullback X π₀) J R) →
  ∃ V', IsLogBlowup (pullback X π₀) V V' ∧ (∀ R ∈ V', IsSncAt (pullback X π₀) R ∧ ∀ J ∈ Js, IsPrincipalAt (pullback V J) R) ∧
    ∀ R ∈ V, (∀ J ∈ Js, IsPrincipalAt J R) → R ∈ V'

def ToricPrincipalizationOfGoodOverBase (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (X : PointSpace Λ K) (π₀ : IdealSheaf Λ K)
    (V : PointSpace Λ K) (Js : List (IdealSheaf Λ K)) (p : ℕ), p.Prime → ¬ IsUnit (p : Λ) → (∀ R ∈ X, (p : K) ∈ π₀ R) → (∀ R ∈ X, ∀ i, algebraMap Λ K (t i) ∈ π₀ R) →
  IsGoodOverBase X π₀ V → (∀ R ∈ V, IsPrincipalAt (pullback X π₀) R ∨ IsSncAt (pullback X π₀) R) →
  (∀ J ∈ Js, IsCoherentIdeal V J ∧ ∀ R ∈ V, IsMonomialIdealAt (pullback X π₀) J R) →
  ∃ V', IsLogBlowup (pullback X π₀) V V' ∧ (∀ R ∈ V', IsSncAt (pullback X π₀) R ∧ ∀ J ∈ Js, IsPrincipalAt (pullback V J) R) ∧
    ∀ R ∈ V, IsSncAt (pullback X π₀) R → (∀ J ∈ Js, IsPrincipalAt J R) → R ∈ V'

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
