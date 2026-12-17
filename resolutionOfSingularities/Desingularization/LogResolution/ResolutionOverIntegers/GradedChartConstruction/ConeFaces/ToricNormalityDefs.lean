import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SaturatedMonomialChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.ToroidalZariskiCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentToricFaceDuality
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SaturatedMonomialChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.NonnegOrthant
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

def monomialSubalgebra (A : Subalgebra k K) {r l : ℕ} (e : Fin r → Kˣ) (v : Fin l → K') (S : Set ((Fin r → ℤ) × (Fin l → ℤ))) :
    Subalgebra k K' :=
  Algebra.adjoin k (((mapToExtensionField (K' := K') A : Subalgebra k K') : Set K') ∪
    {f | ∃ q ∈ S, f = algebraMap K K' (unitMonomial e q.1) * laurentMonomial v q.2})

def addNegBasisSubmonoid {r l : ℕ} (M0 : AddSubmonoid ((Fin r → ℤ) × (Fin l → ℤ))) (U : Set (Fin r)) :
    AddSubmonoid ((Fin r → ℤ) × (Fin l → ℤ)) :=
  M0 ⊔ AddSubmonoid.closure {q | ∃ i ∈ U, q = (-(Pi.single i 1 : Fin r → ℤ), 0)}

def MemIdeal {A : Subalgebra k K} (𝔭 : Ideal A) (x : K) : Prop := ∃ h : x ∈ A, (⟨x, h⟩ : A) ∈ 𝔭

def LiesOver {A : Subalgebra k K} (B : Subalgebra k K') (P : Ideal B) (𝔭 : Ideal A) : Prop :=
  ∀ a : A, a ∈ 𝔭 ↔ ∃ h : algebraMap K K' (a : K) ∈ B, (⟨_, h⟩ : B) ∈ P
end

def ValuationExtendsToFractionField : Prop := ∀ (K : Type u) [Field K] (R : Subring K), (∀ x : K, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x = a / b) →
  ∀ v : K → WithTop ℤ, (∀ f ∈ R, ∀ g ∈ R, v (f * g) = v f + v g ∧ min (v f) (v g) ≤ v (f + g)) →
  (∀ f ∈ R, v f = ⊤ ↔ f = 0) → ∃ w : AddValuation K (WithTop ℤ), ∀ f ∈ R, w f = v f

def ExistsGaussValuationExtension : Prop := ∀ (K K' : Type u) [Field K] [Field K'] [Algebra K K'] {l : ℕ} (v : Fin l → K'),
  AlgebraicIndependent K v → IntermediateField.adjoin K (Set.range v) = ⊤ →
  ∀ (w : AddValuation K (WithTop ℤ)) (u : Fin l → ℤ), ∃ ν : AddValuation K' (WithTop ℤ),
    ∀ (D : Finset (Fin l → ℤ)) (c : (Fin l → ℤ) → K),
      ν (∑ b ∈ D, algebraMap K K' (c b) * laurentMonomial v b) = D.inf (fun b => w (c b) + (((∑ j, u j * b j : ℤ)) : WithTop ℤ))

def FarkasFaceMultipleMem : Prop := ∀ {n l m : ℕ} (g : Fin m → (Fin n → ℤ) × (Fin l → ℤ)) (w : (Fin n → ℤ) × (Fin l → ℤ)),
  (∀ lam : ((Fin n → ℤ) × (Fin l → ℤ)) →+ ℤ, (∀ q ∈ AddSubmonoid.closure (Set.range g), 0 ≤ lam q) →
    (∀ q ∈ AddSubmonoid.closure (Set.range g), -q ∈ AddSubmonoid.closure (Set.range g) → lam q = 0) →
    (∀ q ∈ AddSubmonoid.closure (Set.range g), -q ∉ AddSubmonoid.closure (Set.range g) → 0 < lam q) → 0 ≤ lam w) →
  ∃ N : ℕ, 0 < N ∧ N • w ∈ AddSubmonoid.closure (Set.range g)

def IsSaturatedModuloNegBasis : Prop := ∀ {r l : ℕ} (M0 : AddSubmonoid ((Fin r → ℤ) × (Fin l → ℤ))) (U : Set (Fin r)),
  (∀ i, ((Pi.single i 1 : Fin r → ℤ), (0 : Fin l → ℤ)) ∈ M0) →
  ∀ (y : (Fin r → ℤ) × (Fin l → ℤ)) (N : ℕ), 0 < N → N • y ∈ addNegBasisSubmonoid M0 U →
    ∃ z : Fin r → ℤ, (∀ i, i ∉ U → z i = 0) ∧ y - (z, 0) ∈ saturation M0

variable (k : Type u) [CommRing k]

def ValuationNonnegOfIsIntegral : Prop := ∀ (K' : Type u) [Field K'] [Algebra k K'] (B : Subalgebra k K') (ν : AddValuation K' (WithTop ℤ)),
  (∀ b ∈ B, 0 ≤ ν b) → ∀ f : K', IsIntegral B f → 0 ≤ ν f

def AdjoinInvLaurentExpansionOfMem : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] (A : Subalgebra k K) (g : K), g ∈ A → ∀ {l : ℕ} (t : Fin l → K'ˣ),
  ∀ x ∈ Algebra.adjoin k ((mapToExtensionField (K' := K') A : Set K') ∪ {(algebraMap K K' g)⁻¹} ∪
      Set.range (fun i => (t i : K')) ∪ Set.range (fun i => ((t i)⁻¹ : K'ˣ) : Fin l → K')),
    ∃ (D : Finset (Fin l → ℤ)) (c : (Fin l → ℤ) → K), (∀ b, ∃ N : ℕ, g ^ N * c b ∈ A) ∧
      x = ∑ b ∈ D, algebraMap K K' (c b) * laurentMonomial (fun i => (t i : K')) b

def NegBasisNotMemFaceSubmonoid : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] (A : Subalgebra k K) {r l : ℕ} (e : Fin r → Kˣ) (v : Fin l → K')
  (M0 : AddSubmonoid ((Fin r → ℤ) × (Fin l → ℤ))), (∀ i, (e i : K) ∈ A) →
  (∀ i, ((Pi.single i 1 : Fin r → ℤ), (0 : Fin l → ℤ)) ∈ M0) →
  ∀ (P : Ideal (monomialSubalgebra A e v (saturation M0))), P.IsPrime → ∀ 𝔭 : Ideal A, 𝔭.IsPrime → LiesOver (monomialSubalgebra A e v (saturation M0)) P 𝔭 →
    ∀ j, MemIdeal 𝔭 (e j : K) → ((-(Pi.single j 1 : Fin r → ℤ)), (0 : Fin l → ℤ)) ∉ addNegBasisSubmonoid M0 {i | ¬ MemIdeal 𝔭 (e i : K)}

def MonomialMulLocallyMem : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] (A : Subalgebra k K) {r l : ℕ} (e : Fin r → Kˣ) (v : Fin l → K')
  (M0 : AddSubmonoid ((Fin r → ℤ) × (Fin l → ℤ))), (∀ i, (e i : K) ∈ A) →
  ∀ 𝔭 : Ideal A, 𝔭.IsPrime → ∀ (a z : Fin r → ℤ) (b : Fin l → ℤ), (∀ i, z i ≠ 0 → ¬ MemIdeal 𝔭 (e i : K)) →
    (a - z, b) ∈ saturation M0 → ∀ x ∈ localizationAt A 𝔭, ∃ s : A, s ∉ 𝔭 ∧
      algebraMap K K' ((s : K) * x * unitMonomial e a) * laurentMonomial v b ∈ monomialSubalgebra A e v (saturation M0)

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality
