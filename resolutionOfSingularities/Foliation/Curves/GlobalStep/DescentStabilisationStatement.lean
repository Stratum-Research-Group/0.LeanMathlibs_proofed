import Foliation.Curves.GlobalStep.InvariantIdealBlowupStatements

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels

universe u

def DescentStabilizesUniformly : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W V : Model k K),
    HasCoherentNonGoodLocus D X → IsPrincipalizingBlowupModel D X W → IsPreGood D X W V →
    ∀ m : ℕ, 0 < m → (∀ R ∈ V, ∃ G : K, IsDeltaLocalEquation D X W m R G) →
    ∀ a : IdealSheaf k K, IsCosupportedInNonGoodLocus D X V a →
      ∃ k₀ : ℕ, ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
        (ch : KummerChart D X W V L), ch.m = m → ∀ (r' : ℕ) (f : Fin r' → K), IsGeneratedOn ch.A a (Set.range f) →
          ch.derivativeIdeal f (k₀ + 1) = ch.derivativeIdeal f k₀

end Foliation.Curves.GlobalStep
