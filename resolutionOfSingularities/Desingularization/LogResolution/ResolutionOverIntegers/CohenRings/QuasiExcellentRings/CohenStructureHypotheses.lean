import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.LocalResolutionReduction
open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

def ExistsCohenRing : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p], IsFrobeniusFinite p κ →
    ∃ (O : Type u) (_ : CommRing O) (_ : IsDomain O) (_ : IsDiscreteValuationRing O), IsCohenRing p κ O

def ExistsCoefficientRingHomLift : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CharP (ResidueField O) p],
    maximalIdeal O = Ideal.span {(p : O)} → IsAdicComplete (maximalIdeal O) O → IsFrobeniusFinite p (ResidueField O) →
    ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A], IsAdicComplete (maximalIdeal A) A →
    ∀ ψ : ResidueField O →+* ResidueField A,
      ∃ φ : O →+* A, (residue A).comp φ = ψ.comp (residue O)

def ExistsFinitePBasis : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p], IsFrobeniusFinite p κ →
    ∃ (e : ℕ) (s : Fin e → κ), IsPBasis p s

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
