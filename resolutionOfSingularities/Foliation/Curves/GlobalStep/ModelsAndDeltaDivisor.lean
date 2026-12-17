import Mathlib
import Foliation.Compat.Torification.LogBlowupsAndTaylorIdeals
import Foliation.Statement.LogCanonicalModification

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Statement.CompleteModels

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def spaceOfAffineCharts {s : ℕ} (AX : Fin s → Subalgebra k K) : Model k K :=
  {R | IsLocalRingOfModel k AX R}

def nonGoodLocus (D : Derivation k K K) (X : Model k K) : Set (Subalgebra k K) :=
  {R | R ∈ X ∧ ¬ InLogCanonicalLocus k D R}

def nonGoodLocusIdeal (D : Derivation k K K) (X : Model k K) : IdealSheaf k K :=
  fun R => {f | f ∈ R ∧ ∀ R' ∈ X, R ≤ R' → ¬ InLogCanonicalLocus k D R' → f ∈ nonUnits R'}

def IsPrincipalizingBlowupModel (D : Derivation k K K) (X W : Model k K) : Prop :=
  ∃ J : IdealSheaf k K, IsCoherentIdeal X J ∧ IsCosupportedIn X J (nonGoodLocusIdeal D X) ∧ W = normalizedBlowup X J ∧
    ∀ R ∈ W, ∃ g : K, g ≠ 0 ∧ pullback X (nonGoodLocusIdeal D X) R = spanIn R {g}

def preimageNonGoodLocus (D : Derivation k K K) (X W : Model k K) : Set (Subalgebra k K) :=
  {R | R ∈ W ∧ ∃ R₀ ∈ X, Dominates R R₀ ∧ ¬ InLogCanonicalLocus k D R₀}

def IsPrimeDivisorPoint (W : Model k K) (E : Subalgebra k K) : Prop :=
  E ∈ W ∧ ringKrullDim E = 1

def IsDeltaLocalEquation (D : Derivation k K K) (X W : Model k K) (m : ℕ) (R : Subalgebra k K) (g : K) : Prop :=
  g ≠ 0 ∧ ∀ E : Subalgebra k K, IsPrimeDivisorPoint W E → R ≤ E →
    ∀ ν : AddValuation K (WithTop ℤ), IsNormalizedValuationOf ν (E : Set K) →
      ∀ OX ∈ X, ValuationDominates ν (OX : Set K) →
        (InLogCanonicalLocus k D OX → ν g = 0) ∧
        (¬ InLogCanonicalLocus k D OX → ∀ l : K, IsLocalGeneratorAt k D OX l →
          OrderOfDerivationEq ν (fun a => l * D a) m (ν g))

def IsPreGood (D : Derivation k K K) (X W V : Model k K) : Prop :=
  IsOpenSubspace V W ∧ ∃ m : ℕ, 0 < m ∧ (∀ R ∈ V, ∃ g : K, IsDeltaLocalEquation D X W m R g) ∧
    ∀ μ : AddValuation K (WithTop ℤ), IsDivisorial k μ →
      ∀ R ∈ V, ValuationDominates μ (R : Set K) → R ∈ preimageNonGoodLocus D X W →
        ∀ OX ∈ X, ValuationDominates μ (OX : Set K) →
          ∀ l : K, IsLocalGeneratorAt k D OX l →
            ∀ g : K, IsDeltaLocalEquation D X W m R g → OrderOfDerivationLE μ (fun a => l * D a) m (μ g)

end Foliation.Curves.GlobalStep
