import Mathlib
import Foliation.Statement.EquivariantResolutionHypothesis
import Foliation.EquivariantResolution.MaxContactLemmaStatements
import ResolutionCharZero.MaximalContact.Tuning

universe u

open AlgebraicGeometry CategoryTheory Opposite

namespace Foliation.EquivariantResolution

open Statement Hironaka

def PreservedIdealSheafLattice : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) (θ : SchemeDerivation k X p),
    θ.Preserves ⊤ ∧ θ.Preserves ⊥ ∧
    ∀ I J : X.IdealSheafData, θ.Preserves I → θ.Preserves J →
      θ.Preserves (I ⊔ J) ∧ θ.Preserves (I ⊓ J) ∧ θ.Preserves (I * J) ∧ ∀ n : ℕ, θ.Preserves (I ^ n)

def PreservesDerivIdealIterAndTuned : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (θ : SchemeDerivation k X p) (I : X.IdealSheafData), θ.Preserves I →
      (∀ r : ℕ, θ.Preserves (derivIdealSheafIter k p r I)) ∧ ∀ m s : ℕ, θ.Preserves (tunedSheaf k p I m s)

def PreservesTunedOfLocallyInMaxContactDer : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (W : X.IdealSheafData) (μ s : ℕ) (η : SchemeDerivation k X p),
    LocallyInIdealDerivations η (derivIdealSheafIter k p (μ - 1) W) → η.Preserves (tunedSheaf k p W μ s)

def PreservesClosureOfOpenSubscheme : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) (θ : SchemeDerivation k X p)
    (V : X.Opens) (θV : SchemeDerivation k V.toScheme (V.ι ≫ p)) (J : V.toScheme.IdealSheafData),
    θV.IsLift V.ι θ → θV.Preserves J → QuasiCompact (J.subschemeι ≫ V.ι) →
      θ.Preserves (J.subschemeι ≫ V.ι).ker

end Foliation.EquivariantResolution
