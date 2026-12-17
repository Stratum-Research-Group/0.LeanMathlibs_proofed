import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealSheafAndIntegralClosureProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.BallPresentationsAndTorsors
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.KrullAndValuativeTopologyProperties
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
def closureIdeal (ξ : Subalgebra k K) : IdealSheaf k K := fun R => {f | f ∈ R ∧ (R ≤ ξ → f ∈ nonUnitsIn ξ)}
def IsResidueMap (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') : Prop :=
  Function.Surjective ρ ∧ ∀ f : ξ, ρ f = 0 ↔ ¬ IsUnitIn ξ (f : K)
def residueImageSet {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') (S : Set K) : Set K' := {z | ∃ f : ξ, (f : K) ∈ S ∧ ρ f = z}
def residueImage {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') (R : Subalgebra k K) : Subalgebra k K' := (R.comap ξ.val).map ρ
def IsSimpleNormalCrossings {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) : Prop := ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i
def IsEssentiallyFiniteType (R : Subalgebra k K) : Prop := ∃ A : Subalgebra k K, A.FG ∧ IsFractionSubalgebra A ∧ R ∈ spec A
def IsCutOutByBoundary (π : IdealSheaf k K) (ξ R : Subalgebra k K) (r c : ℕ) : Prop :=
  ∃ (C : LogCoordinates R (π R)) (b : Fin c ↪ Fin C.c), IsSimpleNormalCrossings C ∧ C.r = r ∧
    closureIdeal ξ R = spanIn R (Set.range (fun i => (C.e i : K)) ∪ Set.range (fun l => C.y (b l)))
def HasResidueCoeffs {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') {c : ℕ} (y : Fin c → K) (f : K) (a : Fin c → K') : Prop :=
  ∃ g : Fin c → ξ, f = ∑ l, (g l : K) * y l ∧ ∀ l, a l = ρ (g l)
def IsMinimalGenerators (ξ : Subalgebra k K) {c : ℕ} (y : Fin c → K) : Prop :=
  nonUnitsIn ξ = spanIn ξ (Set.range y) ∧ ∀ g : Fin c → K, (∀ l, g l ∈ ξ) → ∑ l, g l * y l ∈
    ((Submodule.span ξ (nonUnitsIn ξ) * Submodule.span ξ (nonUnitsIn ξ) : Submodule ξ K) : Set K) → ∀ l, g l ∈ nonUnitsIn ξ
def conormalMinors {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') {c : ℕ} (y : Fin c → K) (I : Set K) : Set K' :=
  {δ | ∃ (f : Fin c → K) (a : Fin c → Fin c → K'), (∀ i, f i ∈ I ∧ HasResidueCoeffs ρ y (f i) (a i)) ∧ δ = (Matrix.of a).det}
def mulInverseIdeal (S : Subalgebra k K') (Δ : Set K') : Set K' :=
  spanIn S {x | ∃ δ ∈ Δ, ∃ z : K', (∀ δ' ∈ Δ, z * δ' ∈ S) ∧ x = z * δ}
def JacobianCriterion (R : Subalgebra k K) (I : Set K) (c : ℕ) : Prop :=
  ∃ (f : Fin c → K) (D : Fin c → Derivation (Desingularization.LogResolution.primeSubfield k) K K), (∀ i, f i ∈ I) ∧ (∀ l, ∀ g ∈ R, D l g ∈ R) ∧
    IsUnitIn R (Matrix.of fun i l => D l (f i)).det
def IsEtaleCoordinates (R : Subalgebra k K) {n : ℕ} (t : Fin n → K) (D : Fin n → Derivation (Desingularization.LogResolution.primeSubfield k) K K) : Prop :=
  (∀ m, t m ∈ R) ∧ (∀ m, ∀ g ∈ R, D m g ∈ R) ∧ (∀ l m, D l (t m) = if l = m then 1 else 0) ∧
  ∀ (M : Type u) [CommRing M] [Algebra k M] (σ : K →ₐ[Desingularization.LogResolution.primeSubfield k] M) (δ : K →ₗ[Desingularization.LogResolution.primeSubfield k] M),
    (∀ f g, δ (f * g) = σ f * δ g + σ g * δ f) → ∀ f, δ f = ∑ m, σ (D m f) * δ (t m)
end
variable (k : Type u) [Field k]

structure RegularParameterProperties : Prop where
  normal : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {πR} (C : LogCoordinates R πR), IsEssentiallyFiniteType R → IsSimpleNormalCrossings C → IsNormal R
  mem : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {πR} (C : LogCoordinates R πR), IsEssentiallyFiniteType R → IsSimpleNormalCrossings C →
    (∀ i, (C.e i : K) ∈ nonUnitsIn R) ∧ (∀ l, C.y l ∈ nonUnitsIn R) ∧ (∀ l, C.W l ∈ R) ∧
    nonUnitsIn R = spanIn R (Set.range (fun i => (C.e i : K)) ∪ Set.range C.y) ∧
    radicalIn R πR = radicalIn R {∏ i, (C.e i : K)}
  indep : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {πR} (C : LogCoordinates R πR), IsEssentiallyFiniteType R → IsSimpleNormalCrossings C →
    ∀ (a : Fin C.r → K) (b : Fin C.c → K), (∀ i, a i ∈ R) → (∀ l, b l ∈ R) →
    ∑ i, a i * C.e i + ∑ l, b l * C.y l ∈
      ((Submodule.span R (nonUnitsIn R) * Submodule.span R (nonUnitsIn R) : Submodule R K) : Set K) →
    (∀ i, a i ∈ nonUnitsIn R) ∧ ∀ l, b l ∈ nonUnitsIn R
  face : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {πR} (C : LogCoordinates R πR), IsEssentiallyFiniteType R → IsSimpleNormalCrossings C →
    ∀ (A : Finset (Fin C.r)) (B : Finset (Fin C.c)), ∃ ξ ∈ spec R,
      closureIdeal ξ R = spanIn R ((fun i => (C.e i : K)) '' A ∪ C.y '' B) ∧ (∀ i, i ∉ A → IsUnitIn ξ (C.e i)) ∧
      (∀ l, l ∉ B → IsUnitIn ξ (C.y l)) ∧ ∀ (K' : Type u) [Field K'] [Algebra k K'] (ρ : ξ →ₐ[k] K'), IsResidueMap ξ ρ →
        Algebra.trdeg k K = (A.card + B.card : ℕ) + Algebra.trdeg k K'
  mono : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {πR} (C : LogCoordinates R πR), IsEssentiallyFiniteType R → IsSimpleNormalCrossings C →
    ∀ m ∈ R, m ≠ 0 → πR ⊆ radicalIn R {m} → ∃ a : Fin C.r → ℕ, IsUnitIn R (m / ∏ i, (C.e i : K) ^ a i)
  coord : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {πR} (C : LogCoordinates R πR), IsEssentiallyFiniteType R → IsSimpleNormalCrossings C →
    ∃ D : Fin (C.r + C.c + C.d) → Derivation (Desingularization.LogResolution.primeSubfield k) K K,
      IsEtaleCoordinates R (Fin.append (Fin.append (fun i => (C.e i : K)) C.y) C.W) D

def LocalGenerationOnChart : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (O ξ : Subalgebra k K) (I J N₀ : Submodule O K) (r c e₁ : ℕ)
  (x : Fin r → K), IsNoetherianRing O → IsLocalSubalgebra ξ → O ≤ ξ → (∀ f, f ∈ I ↔ f ∈ O ∧ f ∈ nonUnitsIn ξ) → I ≤ J → J ≤ 1 →
  (∀ i, x i ∈ I) → N₀ ≤ I → J ^ e₁ * N₀ ≤ I * I ⊔ Submodule.span O (Set.range x) →
  ∃ e₀ : ℕ, ∀ e ≥ e₀, ∀ b > e, ∀ j ∈ J, IsUnitIn ξ j → ∀ B : Subalgebra k K, IsLocalSubalgebra B → B ≤ ξ →
    IsLocalizationOf (Algebra.adjoin k ((O : Set K) ∪ (fun f => f / j) '' J ∪ Set.range (fun i => x i / j ^ (e + b)) ∪
      (fun f => f / j ^ b) '' I)) B →
    (∀ z ∈ Algebra.adjoin k ((O : Set K) ∪ (fun f => f / j) '' J), z ∈ nonUnitsIn ξ → z / j ^ (b - e) ∈ closureIdeal ξ B) ∧
    (∀ z ∈ B, ∃ n ∈ Algebra.adjoin k ((O : Set K) ∪ (fun f => f / j) '' J),
      ∃ s ∈ Algebra.adjoin k ((O : Set K) ∪ (fun f => f / j) '' J), IsUnitIn B s ∧ z - n / s ∈ closureIdeal ξ B) ∧
    ∀ y : Fin c → K, (∀ l, y l ∈ I) →
      (∀ f ∈ I, ∃ (σ : K) (α : Fin c → K) (N : ℕ), σ ∈ J ^ N ∧ (∀ l, α l ∈ J ^ N) ∧ IsUnitIn B (σ / j ^ N) ∧
        σ * f - ∑ l, α l * y l ∈ N₀) →
      closureIdeal ξ B = spanIn B (Set.range (fun i => x i / j ^ (e + b)) ∪ Set.range (fun l => y l / j ^ b))
def LiftsSncCoordinatesFromClosure : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (B ξ A' : Subalgebra k K)
  (ρ : ξ →ₐ[k] K') (πB : Set K) (π' : Set K') (r c : ℕ) (x : Fin r → K) (y : Fin c → K) (φ : ξ),
  Algebra.EssFiniteType k K → IsLocalSubalgebra B → IsLocalSubalgebra ξ → B ≤ ξ → A' ≤ B → IsResidueMap ξ ρ → IsEssentiallyFiniteType (residueImage ρ B) → (∀ i, x i ≠ 0) →
  closureIdeal ξ B = spanIn B (Set.range x ∪ Set.range y) → Algebra.trdeg k K = (r + c : ℕ) + Algebra.trdeg k K' →
  residueImage ρ B ≤ residueImage ρ A' → (φ : K) ∈ A' → IsUnitIn ξ (φ : K) → (∀ z ∈ A', z ∈ nonUnitsIn ξ → z / (φ : K) ∈ closureIdeal ξ B) →
  (∃ C' : LogCoordinates (residueImage ρ B) π', IsSimpleNormalCrossings C') → radicalIn (residueImage ρ B) π' = radicalIn (residueImage ρ B) {ρ φ} →
  radicalIn B πB = radicalIn B {(φ : K) * ∏ i, x i} → ∃ C : LogCoordinates B πB, IsSimpleNormalCrossings C
def NormalBlowupChartsOfLargePow : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (A : Subalgebra k K) (S : Set K), GlobalPresentations.IsAffineChart A → S.Finite → S ⊆ A →
  ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ a ∈ S, a ≠ 0 → normalizedBlowupChart A S a = Algebra.adjoin k ((A : Set K) ∪
    (fun f => f / a ^ d) '' Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K))
def UnnormalizedBlowupEqNormalized : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (O A T : Subalgebra k K) (S : Set K) (g j : K) (d : ℕ),
  O ≤ A → S.Finite → S ⊆ A → 0 < d → g ≠ 0 → j ≠ 0 →
  (∀ a ∈ S, a ≠ 0 → normalizedBlowupChart A S a = Algebra.adjoin k ((A : Set K) ∪
    (fun f => f / a ^ d) '' Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K))) →
  (∀ h ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K), g * h ∈ O) →
  j / g ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K) → IsLocalSubalgebra T →
  IsLocalizationOf (Algebra.adjoin k ((O : Set K) ∪ (fun h => g * h / j) ''
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K))) T →
  ∃ a ∈ S, a ≠ 0 ∧ T ∈ spec (normalizedBlowupChart A S a) ∧ IsUnitIn T (g * a ^ d / j)
def ConormalGeneratedOfMinorsPrincipal : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (ξ : Subalgebra k K)
  (ρ : ξ →ₐ[k] K') (c : ℕ) (y : Fin c → K) (I : Set K) (S T : Subalgebra k K') (g : K'),
  IsLocalSubalgebra ξ → IsResidueMap ξ ρ → IsMinimalGenerators ξ y → I ⊆ nonUnitsIn ξ → IsLocalSubalgebra T → S ≤ T → g ≠ 0 →
  spanIn T (mulInverseIdeal S (conormalMinors ρ y I)) = spanIn T {g} →
  ∃ f : Fin c → K, (∀ i, f i ∈ I) ∧ ∀ h ∈ I, ∃ α : Fin c → ξ, (∀ i, ρ (α i) ∈ T) ∧ h - ∑ i, (α i : K) * f i ∈
    ((Submodule.span ξ (nonUnitsIn ξ) * Submodule.span ξ (nonUnitsIn ξ) : Submodule ξ K) : Set K)
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
