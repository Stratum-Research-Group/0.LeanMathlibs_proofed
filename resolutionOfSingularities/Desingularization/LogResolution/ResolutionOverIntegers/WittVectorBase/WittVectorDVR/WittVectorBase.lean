import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase

structure IsWittVectorBase (Λ : Type u) [CommRing Λ] (p : ℕ) [Fact p.Prime] (kb : Type u) [Field kb] [CharP kb p]
    [PerfectRing kb p] (toW : Λ →+* WittVector p kb) : Prop where
  inj : Function.Injective toW
  unif : Irreducible (p : Λ)
  res_surj : Function.Surjective fun x : Λ => (toW x).coeff 0
  frob : ∃ φ : Λ →+* Λ, (WittVector.frobenius (p := p) (R := kb)).comp toW = toW.comp φ

end Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase
