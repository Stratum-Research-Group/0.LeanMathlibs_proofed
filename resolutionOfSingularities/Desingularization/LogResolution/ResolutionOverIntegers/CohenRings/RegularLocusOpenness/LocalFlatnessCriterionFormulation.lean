import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.Algebra.Module.Torsion.Basic

open IsLocalRing TensorProduct

universe u v w

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity

def LocalFlatnessCriterion : Prop :=
  ∀ (A : Type u) (B : Type v) (M : Type w) [CommRing A] [CommRing B] [IsLocalRing B] [IsNoetherianRing A]
    [IsNoetherianRing B] [Algebra A B] [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M] [Module.Finite B M]
    (I : Ideal A), I.map (algebraMap A B) ≤ maximalIdeal B →
    Module.Flat (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M)) →
    Function.Injective (TensorProduct.lift ((LinearMap.lsmul A M).comp I.subtype)) →
    Module.Flat A M

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity
