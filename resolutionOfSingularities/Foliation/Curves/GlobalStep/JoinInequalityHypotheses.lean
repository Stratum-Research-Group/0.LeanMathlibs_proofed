import Foliation.Curves.GlobalStep.JoinSetting

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

def DvrExtendsToIntegralClosure : Prop :=
  ∀ (k K L : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] [FiniteDimensional K L] (B : Subalgebra k K), IsAffineChart B →
    ∀ E ∈ spec B, ringKrullDim E = 1 → ∀ ν : AddValuation K (WithTop ℤ), IsNormalizedValuationOf ν (E : Set K) →
    ∃ (μ : AddValuation L (WithTop ℤ)) (n : ℕ), 0 < n ∧ (∀ f : K, μ (algebraMap K L f) = n • ν f) ∧
      ∀ A' : Subalgebra k L, (A' : Set L) = {x | IsIntegral B x} →
        ∃ P : Ideal A', P.IsPrime ∧ P.height = 1 ∧ (∀ a : A', a ∈ P ↔ 0 < μ (a : L)) ∧
          IsNormalizedValuationOf μ (localizationSet k A' P)

def RootCoverDerivationStable (k K : Type u) [Field k] [Field K] [Algebra k K] (θ : K → K) (A : Subalgebra k K) (m : ℕ) (G : K)
    (F : Set K) : Prop :=
  ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (g : L), g ^ m = algebraMap K L G →
    IntermediateField.adjoin K {g} = ⊤ →
    ∀ δ : Derivation k L L, (∀ a : K, δ (algebraMap K L a) = g⁻¹ * algebraMap K L (θ a)) →
    ∀ A' : Subalgebra k L, (A' : Set L) = {x | IsIntegral A x} →
      (∀ x ∈ A', δ x ∈ A') ∧ δ g / g ∈ A' ∧ ∀ f ∈ F, δ (algebraMap K L f) / algebraMap K L f ∈ A'

end Foliation.Curves.GlobalStep
