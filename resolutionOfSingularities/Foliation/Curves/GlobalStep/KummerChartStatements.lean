import Foliation.Curves.GlobalStep.FramesInvariantIdealsPresentations

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Statement.CompleteModels GlobalStep

universe u

def KummerChartExists : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W V : Model k K)
    (A : Subalgebra k K), IsAffineChart A → spec A ⊆ V →
    ∀ l : K, (∀ R ∈ spec A, ∀ R₀ ∈ X, Dominates R R₀ → IsLocalGeneratorAt k D R₀ l) →
    ∀ m : ℕ, 0 < m → ∀ G : K, (∀ R ∈ spec A, IsDeltaLocalEquation D X W m R G) →
    ∀ (r : ℕ) (T : Fin r → K), (∀ i, T i ≠ 0) →
      (∀ E, IsPrimeDivisorPoint W E → E ∈ spec A → E ∉ preimageNonGoodLocus D X W → ∀ i, T i ∈ E ∧ (T i)⁻¹ ∈ E) →
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Algebra k L) (_ : IsScalarTower k K L)
      (ch : KummerChart D X W V L), ch.A = A ∧ ch.l = l ∧ ch.m = m ∧ ch.G = G ∧
        ∃ e : Fin r → Fin ch.r, ∀ i, ch.T (e i) = T i

def ChartsWithGeneratorCover : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W V : Model k K),
    HasCoherentNonGoodLocus D X → IsPrincipalizingBlowupModel D X W → IsPreGood D X W V →
    ∀ m : ℕ, 0 < m → (∀ R ∈ V, ∃ G : K, IsDeltaLocalEquation D X W m R G) →
    ∀ R ∈ V, ∃ A : Subalgebra k K, IsAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ V ∧
      (∃ l : K, ∀ R' ∈ spec A, ∀ R₀ ∈ X, Dominates R' R₀ → IsLocalGeneratorAt k D R₀ l) ∧
      ∃ G : K, ∀ R' ∈ spec A, IsDeltaLocalEquation D X W m R' G

end Foliation.Curves.GlobalStep
