import Mathlib
universe u
namespace Desingularization.SemistableReduction.SemistableModelsOverDvr

def FiniteIntegralClosure : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [IsAlgClosed k] [CharP k p]
    (A F E : Type u) [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field E] [Algebra F E] [Algebra A E] [IsScalarTower A F E] [FiniteDimensional F E],
    Module.Finite A (integralClosure A E)

end Desingularization.SemistableReduction.SemistableModelsOverDvr
