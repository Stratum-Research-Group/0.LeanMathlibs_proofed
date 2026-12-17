import Foliation.Curves.GlobalStep.ModelsAndDeltaDivisor

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Statement.CompleteModels

universe u

def PreGoodIndependentOfModel : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W W' V : Model k K),
    IsNormalVariety X → IsPrincipalizingBlowupModel D X W → IsPrincipalizingBlowupModel D X W' → IsOpenSubspace V W → IsOpenSubspace V W' →
      (IsPreGood D X W V ↔ IsPreGood D X W' V)

def PreGoodUnion : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K),
    IsNormalVariety X → IsPrincipalizingBlowupModel D X W →
    ∀ (ι : Type u) (V : ι → Model k K), (∀ i, IsPreGood D X W (V i)) → IsPreGood D X W (⋃ i, V i)

def PreGoodOfOrderBoundsOnDivisor : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W'' V'' : Model k K),
    IsNormalVariety X → IsPrincipalizingBlowupModel D X W'' → IsOpenSubspace V'' W'' →
    ∀ (m : ℕ), 0 < m → ∀ (c : Subalgebra k K → ℤ) (t : Subalgebra k K → K),

      (∀ E, IsPrimeDivisorPoint W'' E → E ∈ V'' → E ∉ preimageNonGoodLocus D X W'' → c E = 0) →
      (∀ R ∈ V'', t R ≠ 0 ∧ ∀ E, IsPrimeDivisorPoint W'' E → R ≤ E →
        ∀ ν : AddValuation K (WithTop ℤ), IsNormalizedValuationOf ν (E : Set K) → ν (t R) = (c E : WithTop ℤ)) →

      (∀ E, IsPrimeDivisorPoint W'' E → E ∈ V'' → E ∈ preimageNonGoodLocus D X W'' →
        ∀ ν : AddValuation K (WithTop ℤ), IsNormalizedValuationOf ν (E : Set K) →
        ∀ OX ∈ X, ValuationDominates ν (OX : Set K) → ∀ l : K, IsLocalGeneratorAt k D OX l →
          ∀ f : K, f ≠ 0 → (m : ℕ) • ν f + (c E : WithTop ℤ) ≤ (m : ℕ) • ν (l * D f)) →

      (∀ μ : AddValuation K (WithTop ℤ), IsDivisorial k μ →
        ∀ R ∈ V'', ValuationDominates μ (R : Set K) → R ∈ preimageNonGoodLocus D X W'' →
          ∀ OX ∈ X, ValuationDominates μ (OX : Set K) → ∀ l : K, IsLocalGeneratorAt k D OX l →
            OrderOfDerivationLE μ (fun a => l * D a) m (μ (t R))) →
      IsPreGood D X W'' V'' ∧ ∀ R ∈ V'', IsDeltaLocalEquation D X W'' m R (t R)

def RootScaledDerivationPreservesKummerNormalisation : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W V : Model k K),
    IsNormalVariety X → (∀ R ∈ X, (¬ InLogCanonicalLocus k D R ↔ (1 : K) ∉ nonGoodLocusIdeal D X R)) →
    IsPrincipalizingBlowupModel D X W → IsPreGood D X W V →
    ∀ (A : Subalgebra k K), IsAffineChart A → spec A ⊆ V →
    ∀ (l : K), (∀ R ∈ spec A, ∀ R₀ ∈ X, Dominates R R₀ → IsLocalGeneratorAt k D R₀ l) →
    ∀ (m : ℕ) (G : K), 0 < m → (∀ R ∈ spec A, IsDeltaLocalEquation D X W m R G) →
    ∀ (r : ℕ) (T : Fin r → K), (∀ i, T i ≠ 0) →
      (∀ E, IsPrimeDivisorPoint W E → E ∈ spec A → E ∉ preimageNonGoodLocus D X W → ∀ i, T i ∈ E ∧ (T i)⁻¹ ∈ E) →
    ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
      (g : L) (t : Fin r → L), g ^ m = algebraMap K L G → (∀ i, t i ^ m = algebraMap K L (T i)) →
      IntermediateField.adjoin K (insert g (Set.range t)) = ⊤ →
    ∀ (δ : Derivation k L L), (∀ a : K, δ (algebraMap K L a) = g⁻¹ * algebraMap K L (l * D a)) →
    ∀ (A' : Subalgebra k L), (A' : Set L) = {x | IsIntegral A x} →
      (∀ x ∈ A', δ x ∈ A') ∧
      ∀ f : L, f ≠ 0 →
        (∀ P : Ideal A', P.IsPrime → P.height = 1 →
          (∀ R ∈ spec A, (∀ a : A, (a : K) ∈ nonUnits R ↔ ∃ b : A', (b : L) = algebraMap K L a ∧ b ∈ P) →
            R ∉ preimageNonGoodLocus D X W) →
          f ∈ localizationAt A' P ∧ f⁻¹ ∈ localizationAt A' P) →
        δ f / f ∈ A'

end Foliation.Curves.GlobalStep
