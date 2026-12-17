import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

def LogCoordIsSeparatingTranscendenceBasis : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf vk K) (R : Subalgebra vk.integer K),
  IsPoint R → ∀ C : LogCoordinates R (π R),
  AlgebraicIndependent k (Sum.elim (fun i => (C.e i : K)) (Sum.elim C.y C.W)) ∧
  Algebra.IsSeparable (IntermediateField.adjoin k
    (Set.range (Sum.elim (fun i => (C.e i : K)) (Sum.elim C.y C.W)))) K

def TaylorMapExistsUnique : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf vk K) (R : Subalgebra vk.integer K),
  IsPoint R → ∀ C : LogCoordinates R (π R),
  (∀ T : K, ∃ τ : K →ₐ[k] MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K, (∀ f, constantCoeff (τ f) = f) ∧
    IsLogTranslation C T τ ∧ (T ∈ R → ∀ f ∈ R, HasCoeffsIn R (τ f))) ∧
  ∀ {σ : Type} [Finite σ] (τ τ' : K →ₐ[k] MvPowerSeries σ K), (∀ f, constantCoeff (τ f) = f) →
    (∀ f, constantCoeff (τ' f) = f) → (∀ i, τ (C.e i) = τ' (C.e i)) → (∀ i, τ (C.y i) = τ' (C.y i)) →
    (∀ i, τ (C.W i) = τ' (C.W i)) → τ = τ'

def EtaleOfFormallyUnramifiedInjective : Prop := ∀ (P A : Type u) [CommRing P] [CommRing A] [IsDomain P] [IsDomain A]
  [IsIntegrallyClosed P] [Algebra vk.integer P] [Algebra.FiniteType vk.integer P] [Algebra P A] [Algebra.FiniteType P A],
  Function.Injective (algebraMap P A) → Algebra.FormallyUnramified P A → Algebra.Etale P A

def TaylorStableIdealEqSpanTerms : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf vk K) (R : Subalgebra vk.integer K),
  IsPoint R → ∀ (C : LogCoordinates R (π R)) (τ : K →ₐ[k] MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K) (I : Set K),
  (∀ f, constantCoeff (τ f) = f) → IsLogTranslation C 1 τ → I ⊆ R → span R I = I → (∀ f ∈ I, HasCoeffsIn I (τ f)) →
  I = span R (I ∩ {m | ∃ q ∈ C.monoid, q.1 ≠ 0 ∧ m = monomialTerm C.e q})

def TermMemMonomialsAndNonUnitIff : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf vk K) (R : Subalgebra vk.integer K),
  IsPoint R → π R ⊆ R → ∀ (C : LogCoordinates R (π R)), ∀ q ∈ C.monoid, q.1 ≠ 0 →
    monomialTerm C.e q ∈ monomials π R ∧ (monomialTerm C.e q ∈ nonunitsIn R ↔ (q.1⁻¹, -q.2) ∉ C.monoid)
end

section
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
def FaceEqUnitFaceOfGeneralization : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf vk K) (A : Subalgebra vk.integer K) (r c d : ℕ)
  (e : Fin r → Kˣ) (Q F : Set (k × (Fin r → ℤ))) (y : Fin c → K) (W : Fin d → K) (a₀ : k × (Fin r → ℤ)),
  IsLogChart π A e Q y W a₀ → F ⊆ Q → ((1 : k), (0 : Fin r → ℤ)) ∈ F → (∀ a ∈ F, ∀ b ∈ F, (a.1 * b.1, a.2 + b.2) ∈ F) →
  (∀ a ∈ Q, ∀ b ∈ Q, (a.1 * b.1, a.2 + b.2) ∈ F → a ∈ F) → ∀ R ∈ spec A,
  (∀ a ∈ Q, a.1 ≠ 0 → IsUnitIn R (monomialTerm e a) → a ∈ F) →
  ∃ R' ∈ spec A, R ≤ R' ∧ ∀ a ∈ Q, a.1 ≠ 0 → (IsUnitIn R' (monomialTerm e a) ↔ a ∈ F)

def NoFreeCoordOfRadicalMonomials : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf vk K) (R : Subalgebra vk.integer K),
  IsPoint R → ∀ C : LogCoordinates R (π R), nonunitsIn R ⊆ radical R (nonunitsIn R ∩ monomials π R) → C.c = 0
end

section
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
def ExponentEqZeroOfIsUnitTerm : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf vk K) (R : Subalgebra vk.integer K),
  IsPoint R → ∀ (C : LogCoordinates R (π R)) (q : k × (Fin C.r → ℤ)), q.1 ≠ 0 → IsUnitIn R (monomialTerm C.e q) → q.2 = 0
end

section
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
def LogBlowupChartPointTaylorReparam : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf vk K) (R S : Subalgebra vk.integer K),
  IsPoint R → IsPoint S → π R ⊆ R → (∀ f ∈ π R, f ∈ π S) → (π S ⊆ span S (π R)) → ∀ (C : LogCoordinates R (π R)) (q : ℕ → k × (Fin C.r → ℤ)) (n : ℕ),
  (∀ i, q i ∈ C.monoid ∧ (q i).1 ≠ 0) →
  S ∈ spec (normalization (Algebra.adjoin vk.integer ((R : Set K) ∪
    (fun i => monomialTerm C.e ((q i).1 / (q 0).1, (q i).2 - (q 0).2)) '' Set.Iic n))) →
  ∃ C' : LogCoordinates S (π S), ∀ τ τ', IsTaylorMap (k := k) C.e C.y C.W 1 τ → IsTaylorMap (k := k) C'.e C'.y C'.W 1 τ' →
    ∃ cc : (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) → MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K,
      IsReparametrization S cc ∧ ∀ f, τ f = subst cc (τ' f)
end

section
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
def TaylorMapsDifferByReparam : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf vk K) (R : Subalgebra vk.integer K),
  IsPoint R → π R ⊆ R → ∀ (C C' : LogCoordinates R (π R)) τ τ', IsTaylorMap (k := k) C.e C.y C.W 1 τ →
    IsTaylorMap (k := k) C'.e C'.y C'.W 1 τ' →
    ∃ cc : (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) → MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K,
      IsReparametrization R cc ∧ ∀ f, τ f = subst cc (τ' f)
end
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
