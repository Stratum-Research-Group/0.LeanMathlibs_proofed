import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.Definitions
universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.FormallySmoothOverPrimeField (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (ZMod p) K], Algebra.FormallySmooth (ZMod p) K

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.Definitions
