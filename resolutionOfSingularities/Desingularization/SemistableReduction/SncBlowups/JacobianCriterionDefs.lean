import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureAndIdealSheaves
import Desingularization.SemistableReduction.GlobalPresentations.Torification
import Desingularization.SemistableReduction.LogChartAlgebra.DvrPointsAndTubeTopology
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra
universe u
section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
def closureIdeal (ξ : Subalgebra k K) : Desingularization.LogRegularModels.IdealSheaf k K := fun R => {f | f ∈ R ∧ (R ≤ ξ → f ∈ Desingularization.LogRegularModels.nonUnits ξ)}
def IsResidueMap (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') : Prop :=
  Function.Surjective ρ ∧ ∀ f : ξ, ρ f = 0 ↔ ¬ Desingularization.LogRegularModels.IsUnitIn ξ (f : K)
def residueImageSet {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') (S : Set K) : Set K' := {z | ∃ f : ξ, (f : K) ∈ S ∧ ρ f = z}
def residueImage {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') (R : Subalgebra k K) : Subalgebra k K' := (R.comap ξ.val).map ρ
def IsSncLogCoord {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) : Prop := ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i
def IsEssentiallyFiniteType (R : Subalgebra k K) : Prop := ∃ A : Subalgebra k K, A.FG ∧ SpansFractionField A ∧ R ∈ Desingularization.LogRegularModels.spec A
def IsCutOutByBoundary (π : Desingularization.LogRegularModels.IdealSheaf k K) (ξ R : Subalgebra k K) (r c : ℕ) : Prop :=
  ∃ (C : Desingularization.LogRegularModels.LogCoordinates R (π R)) (b : Fin c ↪ Fin C.c), IsSncLogCoord C ∧ C.r = r ∧
    closureIdeal ξ R = Desingularization.LogRegularModels.spanIn R (Set.range (fun i => (C.e i : K)) ∪ Set.range (fun l => C.y (b l)))
def IsResidueCoeffVector {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') {c : ℕ} (y : Fin c → K) (f : K) (a : Fin c → K') : Prop :=
  ∃ g : Fin c → ξ, f = ∑ l, (g l : K) * y l ∧ ∀ l, a l = ρ (g l)
def IsMinimalGeneratingSystem (ξ : Subalgebra k K) {c : ℕ} (y : Fin c → K) : Prop :=
  Desingularization.LogRegularModels.nonUnits ξ = Desingularization.LogRegularModels.spanIn ξ (Set.range y) ∧ ∀ g : Fin c → K, (∀ l, g l ∈ ξ) → ∑ l, g l * y l ∈
    ((Submodule.span ξ (Desingularization.LogRegularModels.nonUnits ξ) * Submodule.span ξ (Desingularization.LogRegularModels.nonUnits ξ) : Submodule ξ K) : Set K) → ∀ l, g l ∈ Desingularization.LogRegularModels.nonUnits ξ
def conormalMinors {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') {c : ℕ} (y : Fin c → K) (I : Set K) : Set K' :=
  {δ | ∃ (f : Fin c → K) (a : Fin c → Fin c → K'), (∀ i, f i ∈ I ∧ IsResidueCoeffVector ρ y (f i) (a i)) ∧ δ = (Matrix.of a).det}
def mulInvIdeal (S : Subalgebra k K') (Δ : Set K') : Set K' :=
  Desingularization.LogRegularModels.spanIn S {x | ∃ δ ∈ Δ, ∃ z : K', (∀ δ' ∈ Δ, z * δ' ∈ S) ∧ x = z * δ}
def SatisfiesJacobianCriterion (R : Subalgebra k K) (I : Set K) (c : ℕ) : Prop :=
  ∃ (f : Fin c → K) (D : Fin c → Derivation k K K), (∀ i, f i ∈ I) ∧ (∀ l, ∀ g ∈ R, D l g ∈ R) ∧
    Desingularization.LogRegularModels.IsUnitIn R (Matrix.of fun i l => D l (f i)).det
def IsEtaleCoordinates (R : Subalgebra k K) {n : ℕ} (t : Fin n → K) (D : Fin n → Derivation k K K) : Prop :=
  (∀ m, t m ∈ R) ∧ (∀ m, ∀ g ∈ R, D m g ∈ R) ∧ (∀ l m, D l (t m) = if l = m then 1 else 0) ∧
  ∀ (M : Type u) [CommRing M] [Algebra k M] (σ : K →ₐ[k] M) (δ : K →ₗ[k] M),
    (∀ f g, δ (f * g) = σ f * δ g + σ g * δ f) → ∀ f, δ f = ∑ m, σ (D m f) * δ (t m)
end
variable (k : Type u) [Field k]

structure SncLogCoordProperties : Prop where
  normal : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {πR} (C : Desingularization.LogRegularModels.LogCoordinates R πR), IsEssentiallyFiniteType R → IsSncLogCoord C → IsNormal R
  mem : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {πR} (C : Desingularization.LogRegularModels.LogCoordinates R πR), IsEssentiallyFiniteType R → IsSncLogCoord C →
    (∀ i, (C.e i : K) ∈ Desingularization.LogRegularModels.nonUnits R) ∧ (∀ l, C.y l ∈ Desingularization.LogRegularModels.nonUnits R) ∧ (∀ l, C.W l ∈ R) ∧
    Desingularization.LogRegularModels.nonUnits R = Desingularization.LogRegularModels.spanIn R (Set.range (fun i => (C.e i : K)) ∪ Set.range C.y) ∧
    Desingularization.LogRegularModels.radical R πR = Desingularization.LogRegularModels.radical R {∏ i, (C.e i : K)}
  indep : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {πR} (C : Desingularization.LogRegularModels.LogCoordinates R πR), IsEssentiallyFiniteType R → IsSncLogCoord C →
    ∀ (a : Fin C.r → K) (b : Fin C.c → K), (∀ i, a i ∈ R) → (∀ l, b l ∈ R) →
    ∑ i, a i * C.e i + ∑ l, b l * C.y l ∈
      ((Submodule.span R (Desingularization.LogRegularModels.nonUnits R) * Submodule.span R (Desingularization.LogRegularModels.nonUnits R) : Submodule R K) : Set K) →
    (∀ i, a i ∈ Desingularization.LogRegularModels.nonUnits R) ∧ ∀ l, b l ∈ Desingularization.LogRegularModels.nonUnits R
  face : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {πR} (C : Desingularization.LogRegularModels.LogCoordinates R πR), IsEssentiallyFiniteType R → IsSncLogCoord C →
    ∀ (A : Finset (Fin C.r)) (B : Finset (Fin C.c)), ∃ ξ ∈ Desingularization.LogRegularModels.spec R,
      closureIdeal ξ R = Desingularization.LogRegularModels.spanIn R ((fun i => (C.e i : K)) '' A ∪ C.y '' B) ∧ (∀ i, i ∉ A → Desingularization.LogRegularModels.IsUnitIn ξ (C.e i)) ∧
      (∀ l, l ∉ B → Desingularization.LogRegularModels.IsUnitIn ξ (C.y l)) ∧ ∀ (K' : Type u) [Field K'] [Algebra k K'] (ρ : ξ →ₐ[k] K'), IsResidueMap ξ ρ →
        Algebra.trdeg k K = (A.card + B.card : ℕ) + Algebra.trdeg k K'
  mono : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {πR} (C : Desingularization.LogRegularModels.LogCoordinates R πR), IsEssentiallyFiniteType R → IsSncLogCoord C →
    ∀ m ∈ R, m ≠ 0 → πR ⊆ Desingularization.LogRegularModels.radical R {m} → ∃ a : Fin C.r → ℕ, Desingularization.LogRegularModels.IsUnitIn R (m / ∏ i, (C.e i : K) ^ a i)
  coord : ∀ {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {πR} (C : Desingularization.LogRegularModels.LogCoordinates R πR), IsEssentiallyFiniteType R → IsSncLogCoord C →
    ∃ D : Fin (C.r + C.c + C.d) → Derivation k K K,
      IsEtaleCoordinates R (Fin.append (Fin.append (fun i => (C.e i : K)) C.y) C.W) D

def ChartBlowupGeneratesClosureIdeal : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (O ξ : Subalgebra k K) (I J N₀ : Submodule O K) (r c e₁ : ℕ)
  (x : Fin r → K), IsNoetherianRing O → IsLocalSubalgebra ξ → O ≤ ξ → (∀ f, f ∈ I ↔ f ∈ O ∧ f ∈ Desingularization.LogRegularModels.nonUnits ξ) → I ≤ J → J ≤ 1 →
  (∀ i, x i ∈ I) → N₀ ≤ I → J ^ e₁ * N₀ ≤ I * I ⊔ Submodule.span O (Set.range x) →
  ∃ e₀ : ℕ, ∀ e ≥ e₀, ∀ b > e, ∀ j ∈ J, Desingularization.LogRegularModels.IsUnitIn ξ j → ∀ B : Subalgebra k K, IsLocalSubalgebra B → B ≤ ξ →
    IsLocalizationOf (Algebra.adjoin k ((O : Set K) ∪ (fun f => f / j) '' J ∪ Set.range (fun i => x i / j ^ (e + b)) ∪
      (fun f => f / j ^ b) '' I)) B →
    (∀ z ∈ Algebra.adjoin k ((O : Set K) ∪ (fun f => f / j) '' J), z ∈ Desingularization.LogRegularModels.nonUnits ξ → z / j ^ (b - e) ∈ closureIdeal ξ B) ∧
    (∀ z ∈ B, ∃ n ∈ Algebra.adjoin k ((O : Set K) ∪ (fun f => f / j) '' J),
      ∃ s ∈ Algebra.adjoin k ((O : Set K) ∪ (fun f => f / j) '' J), Desingularization.LogRegularModels.IsUnitIn B s ∧ z - n / s ∈ closureIdeal ξ B) ∧
    ∀ y : Fin c → K, (∀ l, y l ∈ I) →
      (∀ f ∈ I, ∃ (σ : K) (α : Fin c → K) (N : ℕ), σ ∈ J ^ N ∧ (∀ l, α l ∈ J ^ N) ∧ Desingularization.LogRegularModels.IsUnitIn B (σ / j ^ N) ∧
        σ * f - ∑ l, α l * y l ∈ N₀) →
      closureIdeal ξ B = Desingularization.LogRegularModels.spanIn B (Set.range (fun i => x i / j ^ (e + b)) ∪ Set.range (fun l => y l / j ^ b))
def ExistsSncLogCoordOfResidue : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (B ξ A' : Subalgebra k K)
  (ρ : ξ →ₐ[k] K') (πB : Set K) (π' : Set K') (r c : ℕ) (x : Fin r → K) (y : Fin c → K) (φ : ξ),
  IsLocalSubalgebra B → IsLocalSubalgebra ξ → B ≤ ξ → A' ≤ B → IsResidueMap ξ ρ → IsEssentiallyFiniteType (residueImage ρ B) → (∀ i, x i ≠ 0) →
  closureIdeal ξ B = Desingularization.LogRegularModels.spanIn B (Set.range x ∪ Set.range y) → Algebra.trdeg k K = (r + c : ℕ) + Algebra.trdeg k K' →
  residueImage ρ B ≤ residueImage ρ A' → (φ : K) ∈ A' → Desingularization.LogRegularModels.IsUnitIn ξ (φ : K) → (∀ z ∈ A', z ∈ Desingularization.LogRegularModels.nonUnits ξ → z / (φ : K) ∈ closureIdeal ξ B) →
  (∃ C' : Desingularization.LogRegularModels.LogCoordinates (residueImage ρ B) π', IsSncLogCoord C') → Desingularization.LogRegularModels.radical (residueImage ρ B) π' = Desingularization.LogRegularModels.radical (residueImage ρ B) {ρ φ} →
  Desingularization.LogRegularModels.radical B πB = Desingularization.LogRegularModels.radical B {(φ : K) * ∏ i, x i} → ∃ C : Desingularization.LogRegularModels.LogCoordinates B πB, IsSncLogCoord C
def NormalizedBlowupChartEqAdjoinPow : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (A : Subalgebra k K) (S : Set K), Desingularization.LogRegularModels.IsAffineChart A → S.Finite → S ⊆ A →
  ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ a ∈ S, a ≠ 0 → normalizedBlowupChart A S a = Algebra.adjoin k ((A : Set K) ∪
    (fun f => f / a ^ d) '' Desingularization.LogRegularModels.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K))
def BlowupIdentification : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (O A T : Subalgebra k K) (S : Set K) (g j : K) (d : ℕ),
  O ≤ A → S.Finite → S ⊆ A → 0 < d → g ≠ 0 → j ≠ 0 →
  (∀ a ∈ S, a ≠ 0 → normalizedBlowupChart A S a = Algebra.adjoin k ((A : Set K) ∪
    (fun f => f / a ^ d) '' Desingularization.LogRegularModels.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K))) →
  (∀ h ∈ Desingularization.LogRegularModels.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K), g * h ∈ O) →
  j / g ∈ Desingularization.LogRegularModels.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K) → IsLocalSubalgebra T →
  IsLocalizationOf (Algebra.adjoin k ((O : Set K) ∪ (fun h => g * h / j) ''
    Desingularization.LogRegularModels.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K))) T →
  ∃ a ∈ S, a ≠ 0 ∧ T ∈ Desingularization.LogRegularModels.spec (normalizedBlowupChart A S a) ∧ Desingularization.LogRegularModels.IsUnitIn T (g * a ^ d / j)
def MulInvIdealMinorsHasCoeffs : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (ξ : Subalgebra k K)
  (ρ : ξ →ₐ[k] K') (c : ℕ) (y : Fin c → K) (I : Set K) (S : Subalgebra k K') (p : LocalPresentation k K) (p' : LocalPresentation k K'),
  IsLocalSubalgebra ξ → IsResidueMap ξ ρ → IsMinimalGeneratingSystem ξ y → I ⊆ Desingularization.LogRegularModels.nonUnits ξ → Induces ξ ρ p p' → p'.IsDefinedOver S →
  (∀ f ∈ Desingularization.LogRegularModels.nonUnits ξ, HasCoeffsIn (Desingularization.LogRegularModels.nonUnits ξ) (p.τ f)) → (∀ f ∈ I, HasCoeffsIn I (p.τ f)) →
  ∀ f ∈ mulInvIdeal S (conormalMinors ρ y I), HasCoeffsIn (mulInvIdeal S (conormalMinors ρ y I)) (p'.τ f)
def ConormalGenOfDeltaPrincipal : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (ξ : Subalgebra k K)
  (ρ : ξ →ₐ[k] K') (c : ℕ) (y : Fin c → K) (I : Set K) (S T : Subalgebra k K') (g : K'),
  IsLocalSubalgebra ξ → IsResidueMap ξ ρ → IsMinimalGeneratingSystem ξ y → I ⊆ Desingularization.LogRegularModels.nonUnits ξ → IsLocalSubalgebra T → S ≤ T → g ≠ 0 →
  Desingularization.LogRegularModels.spanIn T (mulInvIdeal S (conormalMinors ρ y I)) = Desingularization.LogRegularModels.spanIn T {g} →
  ∃ f : Fin c → K, (∀ i, f i ∈ I) ∧ ∀ h ∈ I, ∃ α : Fin c → ξ, (∀ i, ρ (α i) ∈ T) ∧ h - ∑ i, (α i : K) * f i ∈
    ((Submodule.span ξ (Desingularization.LogRegularModels.nonUnits ξ) * Submodule.span ξ (Desingularization.LogRegularModels.nonUnits ξ) : Submodule ξ K) : Set K)
def JacobianFailureLocusIsStable : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (R : Subalgebra k K) (I : Set K) (c n : ℕ) (t : Fin n → K)
  (D : Fin n → Derivation k K K) (p : LocalPresentation k K) (f : K), IsLocalSubalgebra R → IsNoetherianRing R → IsEtaleCoordinates R t D → I ⊆ Desingularization.LogRegularModels.nonUnits R →
  Desingularization.LogRegularModels.spanIn R I = I → p.IsDefinedOver R → (∀ g ∈ I, HasCoeffsIn I (p.τ g)) → ¬ SatisfiesJacobianCriterion R I c → f ∈ R →
  (∀ R₁ ∈ Desingularization.LogRegularModels.spec R, I ⊆ Desingularization.LogRegularModels.nonUnits R₁ → ¬ SatisfiesJacobianCriterion R₁ (Desingularization.LogRegularModels.spanIn R₁ I) c → f ∈ Desingularization.LogRegularModels.nonUnits R₁) → HasCoeffsIn (Desingularization.LogRegularModels.nonUnits R) (p.τ f)
def JacobianCriterionIffCut : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (π : Desingularization.LogRegularModels.IdealSheaf k K) (ξ R : Subalgebra k K)
  (ρ : ξ →ₐ[k] K') (c : ℕ), IsEssentiallyFiniteType R → ξ ∈ Desingularization.LogRegularModels.spec R → IsResidueMap ξ ρ → (1 : K) ∈ π R → Desingularization.LogRegularModels.IsLogRegular π R →
  Algebra.trdeg k K = (c : ℕ) + Algebra.trdeg k K' → (SatisfiesJacobianCriterion R (closureIdeal ξ R) c ↔ IsCutOutByBoundary π ξ R 0 c)
end Desingularization.SemistableReduction.SingularLocusIdeals
