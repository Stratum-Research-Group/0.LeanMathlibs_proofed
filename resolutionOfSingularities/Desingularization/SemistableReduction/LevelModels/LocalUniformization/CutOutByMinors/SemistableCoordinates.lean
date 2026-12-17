import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.TorificationAndBallFamilies
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.KrullDomainAndTubeDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
def closureIdeal (ξ : Subalgebra vk.integer K) : IdealSheaf vk K := fun R => {f | f ∈ R ∧ (R ≤ ξ → f ∈ nonunitsIn ξ)}
def IsResidueMap (ξ : Subalgebra vk.integer K) (ρ : ξ →ₐ[vk.integer] K') : Prop :=
  Function.Surjective ρ ∧ ∀ f : ξ, ρ f = 0 ↔ ¬ IsUnitIn ξ (f : K)
def residueImageSet {ξ : Subalgebra vk.integer K} (ρ : ξ →ₐ[vk.integer] K') (S : Set K) : Set K' := {z | ∃ f : ξ, (f : K) ∈ S ∧ ρ f = z}
def residueImage {ξ : Subalgebra vk.integer K} (ρ : ξ →ₐ[vk.integer] K') (R : Subalgebra vk.integer K) : Subalgebra vk.integer K' := (R.comap ξ.val).map ρ
def IsSemistableCoordinates {R : Subalgebra vk.integer K} {πR : Set K} (C : LogCoordinates R πR) : Prop := C.IsSemistable
def IsEssentiallyFiniteType (R : Subalgebra vk.integer K) : Prop := ∃ A : Subalgebra vk.integer K, A.FG ∧ IsFractionSubalgebra A ∧ R ∈ spec A
def ClosureCutOutByCoordinates (π : IdealSheaf vk K) (ξ R : Subalgebra vk.integer K) (r c : ℕ) : Prop :=
  ∃ (C : LogCoordinates R (π R)) (b : Fin c ↪ Fin C.c), IsSemistableCoordinates C ∧ C.r = r ∧
    closureIdeal ξ R = span R (Set.range (fun i => (C.e i : K)) ∪ Set.range (fun l => C.y (b l)))
def IsResidueCoeffVector {ξ : Subalgebra vk.integer K} (ρ : ξ →ₐ[vk.integer] K') {c : ℕ} (y : Fin c → K) (f : K) (a : Fin c → K') : Prop :=
  ∃ g : Fin c → ξ, f = ∑ l, (g l : K) * y l ∧ ∀ l, a l = ρ (g l)
def IsMinimalGeneratingSystem (ξ : Subalgebra vk.integer K) {c : ℕ} (y : Fin c → K) : Prop :=
  nonunitsIn ξ = span ξ (Set.range y) ∧ ∀ g : Fin c → K, (∀ l, g l ∈ ξ) → ∑ l, g l * y l ∈
    ((Submodule.span ξ (nonunitsIn ξ) * Submodule.span ξ (nonunitsIn ξ) : Submodule ξ K) : Set K) → ∀ l, g l ∈ nonunitsIn ξ
def conormalMinors {ξ : Subalgebra vk.integer K} (ρ : ξ →ₐ[vk.integer] K') {c : ℕ} (y : Fin c → K) (I : Set K) : Set K' :=
  {δ | ∃ (f : Fin c → K) (a : Fin c → Fin c → K'), (∀ i, f i ∈ I ∧ IsResidueCoeffVector ρ y (f i) (a i)) ∧ δ = (Matrix.of a).det}
def mulInvSpan (S : Subalgebra vk.integer K') (Δ : Set K') : Set K' :=
  span S {x | ∃ δ ∈ Δ, ∃ z : K', (∀ δ' ∈ Δ, z * δ' ∈ S) ∧ x = z * δ}
def JacobianCriterion (R : Subalgebra vk.integer K) (I : Set K) (c : ℕ) : Prop :=
  ∃ (f : Fin c → K) (D : Fin c → Derivation k K K), (∀ i, f i ∈ I) ∧ (∀ l, ∀ g ∈ R, D l g ∈ R) ∧
    IsUnitIn R (Matrix.of fun i l => D l (f i)).det
def IsEtaleCoordinates (R : Subalgebra vk.integer K) {n : ℕ} (t : Fin n → K) (D : Fin n → Derivation k K K) : Prop :=
  (∀ m, t m ∈ R) ∧ (∀ m, ∀ g ∈ R, D m g ∈ R) ∧ (∀ l m, D l (t m) = if l = m then 1 else 0) ∧
  ∀ (M : Type u) [CommRing M] [Algebra k M] (σ : K →ₐ[k] M) (δ : K →ₗ[k] M),
    (∀ f g, δ (f * g) = σ f * δ g + σ g * δ f) → ∀ f, δ f = ∑ m, σ (D m f) * δ (t m)
end
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

def BlowupChartGeneratesClosureIdeal : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (O ξ : Subalgebra vk.integer K) (I J N₀ : Submodule O K) (r c e₁ : ℕ)
  (x : Fin r → K), IsNoetherianRing O → IsLocalSubalgebra ξ → O ≤ ξ → (∀ f, f ∈ I ↔ f ∈ O ∧ f ∈ nonunitsIn ξ) → I ≤ J → J ≤ 1 →
  (∀ i, x i ∈ I) → N₀ ≤ I → J ^ e₁ * N₀ ≤ I * I ⊔ Submodule.span O (Set.range x) →
  ∃ e₀ : ℕ, ∀ e ≥ e₀, ∀ b > e, ∀ j ∈ J, IsUnitIn ξ j → ∀ B : Subalgebra vk.integer K, IsLocalSubalgebra B → B ≤ ξ →
    IsLocalizationOf (Algebra.adjoin vk.integer ((O : Set K) ∪ (fun f => f / j) '' J ∪ Set.range (fun i => x i / j ^ (e + b)) ∪
      (fun f => f / j ^ b) '' I)) B →
    (∀ z ∈ Algebra.adjoin vk.integer ((O : Set K) ∪ (fun f => f / j) '' J), z ∈ nonunitsIn ξ → z / j ^ (b - e) ∈ closureIdeal ξ B) ∧
    (∀ z ∈ B, ∃ n ∈ Algebra.adjoin vk.integer ((O : Set K) ∪ (fun f => f / j) '' J),
      ∃ s ∈ Algebra.adjoin vk.integer ((O : Set K) ∪ (fun f => f / j) '' J), IsUnitIn B s ∧ z - n / s ∈ closureIdeal ξ B) ∧
    ∀ y : Fin c → K, (∀ l, y l ∈ I) →
      (∀ f ∈ I, ∃ (σ : K) (α : Fin c → K) (N : ℕ), σ ∈ J ^ N ∧ (∀ l, α l ∈ J ^ N) ∧ IsUnitIn B (σ / j ^ N) ∧
        σ * f - ∑ l, α l * y l ∈ N₀) →
      closureIdeal ξ B = span B (Set.range (fun i => x i / j ^ (e + b)) ∪ Set.range (fun l => y l / j ^ b))
def NormalBlowupOfLargePower : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (A : Subalgebra vk.integer K) (S : Set K), GlobalPrincipalization.IsAffineChart A → S.Finite → S ⊆ A →
  ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ a ∈ S, a ≠ 0 → normalizedBlowupChart A S a = Algebra.adjoin vk.integer ((A : Set K) ∪
    (fun f => f / a ^ d) '' Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal A ((Submodule.span A S ^ d : Submodule A K) : Set K))
def MinorProductIsStable : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (ξ : Subalgebra vk.integer K)
  (ρ : ξ →ₐ[vk.integer] K') (c : ℕ) (y : Fin c → K) (I : Set K) (S : Subalgebra vk.integer K') (p : LocalPresentation vk K) (p' : LocalPresentation vk K'),
  IsLocalSubalgebra ξ → IsResidueMap ξ ρ → IsMinimalGeneratingSystem ξ y → I ⊆ nonunitsIn ξ → InducesPresentation ξ ρ p p' → p'.PreservesSubalgebra S →
  (∀ f ∈ nonunitsIn ξ, HasCoeffsIn (nonunitsIn ξ) (p.τ f)) → (∀ f ∈ I, HasCoeffsIn I (p.τ f)) →
  ∀ f ∈ mulInvSpan S (conormalMinors ρ y I), HasCoeffsIn (mulInvSpan S (conormalMinors ρ y I)) (p'.τ f)
def GeneratesConormalOfPrincipalMinors : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (ξ : Subalgebra vk.integer K)
  (ρ : ξ →ₐ[vk.integer] K') (c : ℕ) (y : Fin c → K) (I : Set K) (S T : Subalgebra vk.integer K') (g : K'),
  IsLocalSubalgebra ξ → IsResidueMap ξ ρ → IsMinimalGeneratingSystem ξ y → I ⊆ nonunitsIn ξ → IsLocalSubalgebra T → S ≤ T → g ≠ 0 →
  span T (mulInvSpan S (conormalMinors ρ y I)) = span T {g} →
  ∃ f : Fin c → K, (∀ i, f i ∈ I) ∧ ∀ h ∈ I, ∃ α : Fin c → ξ, (∀ i, ρ (α i) ∈ T) ∧ h - ∑ i, (α i : K) * f i ∈
    ((Submodule.span ξ (nonunitsIn ξ) * Submodule.span ξ (nonunitsIn ξ) : Submodule ξ K) : Set K)
def JacobianFailureLocusIsStable : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (R : Subalgebra vk.integer K) (I : Set K) (c n : ℕ) (t : Fin n → K)
  (D : Fin n → Derivation k K K) (p : LocalPresentation vk K) (f : K), IsLocalSubalgebra R → IsNoetherianRing R → IsEtaleCoordinates R t D → I ⊆ nonunitsIn R →
  span R I = I → p.PreservesSubalgebra R → (∀ g ∈ I, HasCoeffsIn I (p.τ g)) → ¬ JacobianCriterion R I c → f ∈ R →
  (∀ R₁ ∈ spec R, I ⊆ nonunitsIn R₁ → ¬ JacobianCriterion R₁ (span R₁ I) c → f ∈ nonunitsIn R₁) → HasCoeffsIn (nonunitsIn R) (p.τ f)
def JacobianCriterionOffBoundary : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (π : IdealSheaf vk K) (ξ R : Subalgebra vk.integer K)
  (ρ : ξ →ₐ[vk.integer] K') (c : ℕ), IsEssentiallyFiniteType R → ξ ∈ spec R → IsResidueMap ξ ρ → (1 : K) ∈ π R → HasLogCoordinates π R →
  Algebra.trdeg k K = (c : ℕ) + Algebra.trdeg k K' → (JacobianCriterion R (closureIdeal ξ R) c ↔ ClosureCutOutByCoordinates π ξ R 0 c)
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
