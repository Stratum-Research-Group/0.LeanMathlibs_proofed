import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BumpFunction

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent

universe u

variable (k : Type u) [CommRing k]

def IsPrincipalOfNormPowBoundedByMonomial : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j)
  (W : PointSpace k K) (ξ : Subalgebra k K) (J : IdealSheaf k K) (m : K) (e : ℕ), F.IsBlowupModel W → ξ ∈ W → F.IsAdmissibleIdeal F.X J →
  m ∈ boundaryMonoid (pullback F.X F.π) ξ → 0 < e → (∀ w ∈ boundaryTube F {ξ}, idealNorm F.X J w ^ e ≤ w.v m) →
  (∃ w ∈ boundaryTube F {ξ}, idealNorm F.X J w ^ e = w.v m) → IsPrincipalAt (pullback F.X J) ξ

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BumpFunction
