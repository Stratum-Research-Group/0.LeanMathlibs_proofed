import Mathlib

open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.RegularParametersPBasis

def monomial (p : ℕ) {R : Type*} [CommRing R] {D : ℕ} (t : Fin D → R) (a : Fin D → Fin p) : R :=
  ∏ i, t i ^ (a i : ℕ)

def IsPBasisOverPthPowers (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p] {D : ℕ} (t : Fin D → R) : Prop :=
  LinearIndependent (frobenius R p).range (monomial p t) ∧
    Submodule.span (frobenius R p).range (Set.range (monomial p t)) = ⊤

structure RegularParametersAndResiduePBasis (p : ℕ) [Fact p.Prime] (κ R : Type u) [Field κ] [CharP κ p] [CommRing R] [Algebra κ R]
    [IsLocalRing R] [CharP (ResidueField R) p] (d c : ℕ) (u : Fin d → R) (W : Fin c → R) : Prop where
  ffin : (frobenius κ p).Finite
  eft : Algebra.EssFiniteType κ R
  reg : IsRegularLocalRing R
  dim : ringKrullDim R = ((d : ℕ∞) : WithBot ℕ∞)
  rsop : maximalIdeal R = Ideal.span (Set.range u)
  pbasis : IsPBasisOverPthPowers p (fun j => residue R (W j))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.RegularParametersPBasis
