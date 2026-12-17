import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorusFrameOrderConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [CharZero Λ]

def ExistsMonomialFactorOfDvdPow : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (π : IdealSheaf Λ K) (x : Subalgebra Λ K),
    IsChartPoint x → IsSncAt π x → ∀ (f h : K) (D : ℕ), 0 < D → f ∈ x → f ≠ 0 → h ∈ boundaryMonoid π x → f ^ D ∈ spanIn x {h} →
      ∃ m ∈ boundaryMonoid π x, ∃ f' ∈ x, f = m * f' ∧ m ^ D ∈ spanIn x {h}

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
