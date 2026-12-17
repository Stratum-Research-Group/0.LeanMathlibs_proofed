import Desingularization.SemistableReduction.LogChartAlgebra.LogCharts
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

section
variable (k : Type u) [Field k]

def LogCoordSeparatingTranscendenceBasis : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K),
  IsPoint R → ∀ C : Desingularization.LogRegularModels.LogCoordinates R (π R),
  AlgebraicIndependent k (Sum.elim (fun i => (C.e i : K)) (Sum.elim C.y C.W)) ∧
  Algebra.IsSeparable (IntermediateField.adjoin k
    (Set.range (Sum.elim (fun i => (C.e i : K)) (Sum.elim C.y C.W)))) K

def ExistsUniqueTaylorMapAtPoint : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K),
  IsPoint R → ∀ C : Desingularization.LogRegularModels.LogCoordinates R (π R),
  (∀ T : K, ∃ τ : K →ₐ[k] MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K, (∀ f, constantCoeff (τ f) = f) ∧
    IsLogTranslation C T τ ∧ (T ∈ R → ∀ f ∈ R, HasCoeffsIn R (τ f))) ∧
  ∀ {σ : Type} [Finite σ] (τ τ' : K →ₐ[k] MvPowerSeries σ K), (∀ f, constantCoeff (τ f) = f) →
    (∀ f, constantCoeff (τ' f) = f) → (∀ i, τ (C.e i) = τ' (C.e i)) → (∀ i, τ (C.y i) = τ' (C.y i)) →
    (∀ i, τ (C.W i) = τ' (C.W i)) → τ = τ'

def EtaleOfFormallyUnramifiedOverNormalDomain : Prop := ∀ (P A : Type u) [CommRing P] [CommRing A] [IsDomain P] [IsDomain A]
  [IsIntegrallyClosed P] [IsNoetherianRing P] [Algebra P A] [Algebra.FiniteType P A],
  Function.Injective (algebraMap P A) → Algebra.FormallyUnramified P A → Algebra.Etale P A

def TaylorStableIdealMonomial : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K),
  IsPoint R → ∀ (C : Desingularization.LogRegularModels.LogCoordinates R (π R)) (τ : K →ₐ[k] MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K) (I : Set K),
  (∀ f, constantCoeff (τ f) = f) → IsLogTranslation C 1 τ → I ⊆ R → Desingularization.LogRegularModels.spanIn R I = I → (∀ f ∈ I, HasCoeffsIn I (τ f)) →
  I = Desingularization.LogRegularModels.spanIn R (I ∩ {m | ∃ a ∈ C.Q, m = laurentMonomial C.e a})

def MonoidMonomialsAreMonomial : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K),
  IsPoint R → π R ⊆ R → ∀ (C : Desingularization.LogRegularModels.LogCoordinates R (π R)), ∀ a ∈ C.Q, laurentMonomial C.e a ∈ Desingularization.LogRegularModels.monomials π R ∧ (laurentMonomial C.e a ∈ Desingularization.LogRegularModels.nonUnits R ↔ a ≠ 0)
end

section
variable (k : Type u) [Field k]
def LogChartFaceGeneralization : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (A : Subalgebra k K) (r c d : ℕ)
  (e : Fin r → Kˣ) (Q F : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) (a₀ : Fin r → ℤ),
  IsEtaleLogChart π A e Q y W a₀ → F ≤ Q → (∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ F → a ∈ F) → ∀ R ∈ Desingularization.LogRegularModels.spec A,
  (∀ a ∈ Q, Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial e a) → a ∈ F) → ∃ R' ∈ Desingularization.LogRegularModels.spec A, R ≤ R' ∧ ∀ a ∈ Q, (Desingularization.LogRegularModels.IsUnitIn R' (laurentMonomial e a) ↔ a ∈ F)
def NoFreeParametersOnStratum : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K),
  IsPoint R → ∀ C : Desingularization.LogRegularModels.LogCoordinates R (π R), Desingularization.LogRegularModels.nonUnits R ⊆ Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.nonUnits R ∩ Desingularization.LogRegularModels.monomials π R) → C.c = 0
end

section
variable (k : Type u) [Field k]
def MonomialUnitExponentZero : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K),
  IsPoint R → ∀ (C : Desingularization.LogRegularModels.LogCoordinates R (π R)) (a : Fin C.r → ℤ), Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial C.e a) → a = 0
end

section
variable (k : Type u) [Field k]
def LogBlowupPointReparametrization : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (R S : Subalgebra k K),
  IsPoint R → IsPoint S → π R ⊆ R → (∀ f ∈ π R, f ∈ π S) → (π S ⊆ Desingularization.LogRegularModels.spanIn S (π R)) → ∀ (C : Desingularization.LogRegularModels.LogCoordinates R (π R)) (q : ℕ → Fin C.r → ℤ) (n : ℕ),
  (∀ i, q i ∈ C.Q) → S ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((R : Set K) ∪ (fun i => laurentMonomial C.e (q i - q 0)) '' Set.Iic n))) →
  ∃ C' : Desingularization.LogRegularModels.LogCoordinates S (π S), ∀ τ τ', IsTaylorMap (k := k) C.e C.y C.W 1 τ → IsTaylorMap (k := k) C'.e C'.y C'.W 1 τ' →
    ∃ cc : (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) → MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K,
      IsReparametrization S cc ∧ ∀ f, τ f = subst cc (τ' f)
end

section
variable (k : Type u) [Field k]
def TaylorMapUniqueUpToReparametrization : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K),
  IsPoint R → π R ⊆ R → ∀ (C C' : Desingularization.LogRegularModels.LogCoordinates R (π R)) τ τ', IsTaylorMap (k := k) C.e C.y C.W 1 τ →
    IsTaylorMap (k := k) C'.e C'.y C'.W 1 τ' →
    ∃ cc : (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) → MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K,
      IsReparametrization R cc ∧ ∀ f, τ f = subst cc (τ' f)
end
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
