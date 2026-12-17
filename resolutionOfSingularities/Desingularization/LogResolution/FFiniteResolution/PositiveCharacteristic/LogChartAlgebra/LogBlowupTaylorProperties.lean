import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogCharts
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable (k : Type u) [Field k]

def LogCoordIsPBasis : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf k K) (R : Subalgebra k K),
  IsPoint R → ∀ C : LogCoordinates R (π R),
  IsPGenerating R ({f | ∃ a ∈ C.Q, f = laurentMonomial C.e a} ∪ Set.range C.y ∪ Set.range C.W) ∧
  ∀ f : K, ∃! a : ((Fin C.r ⊕ Fin C.c ⊕ Fin C.d) → Fin (ringExpChar K)) → K,
    f = ∑ I, (∏ i, Sum.elim (fun i => (C.e i : K)) (Sum.elim C.y C.W) i ^ (I i : ℕ)) * a I ^ ringExpChar K

def TaylorMapExistsUniqueAtPoint : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf k K) (R : Subalgebra k K),
  IsPoint R → ∀ C : LogCoordinates R (π R),
  (∀ T : K, ∃ τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K, (∀ f, constantCoeff (τ f) = f) ∧
    IsLogTaylorTranslation C T τ ∧ (T ∈ R → ∀ f ∈ R, HasCoeffsIn R (τ f))) ∧
  ∀ {σ : Type} [Finite σ] (τ τ' : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K), (∀ f, constantCoeff (τ f) = f) →
    (∀ f, constantCoeff (τ' f) = f) → (∀ i, τ (C.e i) = τ' (C.e i)) → (∀ i, τ (C.y i) = τ' (C.y i)) →
    (∀ i, τ (C.W i) = τ' (C.W i)) → τ = τ'

def TaylorStableIdealMonomial : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf k K) (R : Subalgebra k K),
  IsPoint R → ∀ (C : LogCoordinates R (π R)) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K) (I : Set K),
  (∀ f, constantCoeff (τ f) = f) → IsLogTaylorTranslation C 1 τ → I ⊆ R → spanIn R I = I → (∀ f ∈ I, HasCoeffsIn I (τ f)) →
  I = spanIn R (I ∩ {m | ∃ a ∈ C.Q, m = laurentMonomial C.e a})

def MonomialsMemMono : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf k K) (R : Subalgebra k K),
  IsPoint R → π R ⊆ R → ∀ (C : LogCoordinates R (π R)), ∀ a ∈ C.Q, laurentMonomial C.e a ∈ monomials π R ∧ (laurentMonomial C.e a ∈ nonUnitsIn R ↔ a ≠ 0)
end

section
variable (k : Type u) [Field k]
def LogChartFaceIsUnitFace : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf k K) (A : Subalgebra k K) (r c d : ℕ)
  (e : Fin r → Kˣ) (Q F : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) (a₀ : Fin r → ℤ),
  IsLogChart π A e Q y W a₀ → F ≤ Q → (∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ F → a ∈ F) → ∀ R ∈ spec A,
  (∀ a ∈ Q, IsUnitIn R (laurentMonomial e a) → a ∈ F) → ∃ R' ∈ spec A, R ≤ R' ∧ ∀ a ∈ Q, (IsUnitIn R' (laurentMonomial e a) ↔ a ∈ F)

def NoFreeParamsAtMonomialPoint : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf k K) (R : Subalgebra k K),
  IsPoint R → ∀ C : LogCoordinates R (π R), nonUnitsIn R ⊆ radicalIn R (nonUnitsIn R ∩ monomials π R) → C.c = 0
end

section
variable (k : Type u) [Field k]
def MonomialUnitExponentEqZero : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf k K) (R : Subalgebra k K),
  IsPoint R → ∀ (C : LogCoordinates R (π R)) (a : Fin C.r → ℤ), IsUnitIn R (laurentMonomial C.e a) → a = 0
end

section
variable (k : Type u) [Field k]
def LogBlowupPointHasLogCoord : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf k K) (R S : Subalgebra k K),
  IsPoint R → IsPoint S → π R ⊆ R → (∀ f ∈ π R, f ∈ π S) → (π S ⊆ spanIn S (π R)) → ∀ (C : LogCoordinates R (π R)) (q : ℕ → Fin C.r → ℤ) (n : ℕ),
  (∀ i, q i ∈ C.Q) → S ∈ spec (normalization (Algebra.adjoin k ((R : Set K) ∪ (fun i => laurentMonomial C.e (q i - q 0)) '' Set.Iic n))) →
  ∃ C' : LogCoordinates S (π S), ∀ τ τ', IsTaylorMap (k := k) C.e C.y C.W 1 τ → IsTaylorMap (k := k) C'.e C'.y C'.W 1 τ' →
    ∃ cc : (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) → MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K,
      IsReparametrization S cc ∧ ∀ f, τ f = subst cc (τ' f)
end

section
variable (k : Type u) [Field k]
def TaylorMapsDifferByReparam : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf k K) (R : Subalgebra k K),
  IsPoint R → π R ⊆ R → ∀ (C C' : LogCoordinates R (π R)) τ τ', IsTaylorMap (k := k) C.e C.y C.W 1 τ →
    IsTaylorMap (k := k) C'.e C'.y C'.W 1 τ' →
    ∃ cc : (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) → MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K,
      IsReparametrization R cc ∧ ∀ f, τ f = subst cc (τ' f)
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
