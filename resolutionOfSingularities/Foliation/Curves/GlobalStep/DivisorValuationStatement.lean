import Foliation.Curves.GlobalStep.FramesInvariantIdealsPresentations

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels GlobalStep

universe u

def DivisorValuationExtendsToChart : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W V : Model k K),
    HasCoherentNonGoodLocus D X → IsPrincipalizingBlowupModel D X W → IsPreGood D X W V →
    ∀ c : IdealSheaf k K, IsCosupportedInNonGoodLocus D X V c →
    ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (ch : KummerChart D X W V L),
    ∀ E : Subalgebra k K, IsPrimeDivisorPoint (normalizedBlowup W (extendByClosure V c)) E → E ∈ normalizedBlowup V c → ch.A ≤ E →
    ∀ ν : AddValuation K (WithTop ℤ), IsNormalizedValuationOf ν (E : Set K) →
      ch.A'.FG ∧
      ∃ (μ : AddValuation L (WithTop ℤ)) (N : ℕ), 0 < N ∧ (∀ f : K, μ (algebraMap K L f) = N • ν f) ∧
        (∀ x ∈ ch.A', 0 ≤ μ x) ∧
        ∀ Bq : Subalgebra k L, ch.A' ≤ Bq → (∀ x ∈ Bq, 0 ≤ μ x) →
          (∃ e ∈ sections ch.A c, e ≠ 0 ∧ ∀ x ∈ sections ch.A c, IsIntegral Bq (algebraMap K L x / algebraMap K L e)) →
          ∀ A'' : Subalgebra k L, (A'' : Set L) = {x | IsIntegral Bq x} →
            ∃ P : Ideal A'', P.IsPrime ∧ P.height = 1 ∧ (∀ a : A'', a ∈ P ↔ 0 < μ (a : L)) ∧
              IsNormalizedValuationOf μ (localizationSet k A'' P)

end Foliation.Curves.GlobalStep
