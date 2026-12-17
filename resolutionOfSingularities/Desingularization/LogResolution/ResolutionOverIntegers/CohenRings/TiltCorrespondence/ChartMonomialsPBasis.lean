import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence

universe w

def ChartMonomialsFormPBasis (p n : ℕ) (S : Type w) [CommRing S] : Prop :=
  ∀ (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (s : ℕ) (c : S), ∃ x : (Fin n → Fin (p ^ s)) → S,
    c - ∑ a, x a ^ (p ^ s) * ∏ i, C.coord i ^ (a i : ℕ) ∈ Ideal.span {(p : S)}

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
