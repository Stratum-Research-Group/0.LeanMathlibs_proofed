import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ResolutionOverIntegersInputs
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

def IsFrobeniusFinite (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] : Prop := (frobenius κ p).Finite

def IsPBasis (p : ℕ) [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {e : ℕ} (s : Fin e → κ) : Prop :=
  LinearIndependent (frobenius κ p).fieldRange (fun a : Fin e → Fin p => ∏ i, s i ^ (a i : ℕ)) ∧
    Submodule.span (frobenius κ p).fieldRange (Set.range fun a : Fin e → Fin p => ∏ i, s i ^ (a i : ℕ)) = ⊤

structure IsCohenRing (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] (O : Type u) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] : Prop where
  maxl : IsLocalRing.maximalIdeal O = Ideal.span {(p : O)}
  complete : IsAdicComplete (IsLocalRing.maximalIdeal O) O
  res : Nonempty (IsLocalRing.ResidueField O ≃+* κ)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
