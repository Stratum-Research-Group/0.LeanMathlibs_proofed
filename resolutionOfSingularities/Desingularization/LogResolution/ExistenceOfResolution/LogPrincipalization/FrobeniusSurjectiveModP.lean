import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ClosedEmbeddingDescentDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FrobeniusSurjectiveModP
section
universe u

def _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IrreducibleAndFrobeniusSurjectiveModP (Λ : Type u) [CommRing Λ] (p : ℕ) : Prop :=
  Irreducible (p : Λ) ∧ ∀ x : Λ, ∃ y : Λ, (p : Λ) ∣ y ^ p - x

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FrobeniusSurjectiveModP
