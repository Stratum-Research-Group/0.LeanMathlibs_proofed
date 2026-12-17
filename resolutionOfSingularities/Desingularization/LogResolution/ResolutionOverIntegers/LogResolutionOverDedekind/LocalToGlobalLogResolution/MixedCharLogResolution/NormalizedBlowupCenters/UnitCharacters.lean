import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.SpecAxioms
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizationIsHomogeneous
universe u
variable {k : Type u} [CommRing k] {j : ℕ}

def unitCharacter (l : Fin j → ℤ) : (Fin j → kˣ) →* kˣ where
  toFun t := ∏ i, t i ^ l i
  map_one' := by simp
  map_mul' t t' := by simp [mul_zpow, Finset.prod_mul_distrib]

def character (l : Fin j → ℤ) : (Fin j → kˣ) →* k := (Units.coeHom k).comp (unitCharacter l)

theorem character_apply (l : Fin j → ℤ) (t : Fin j → kˣ) : character l t = ((unitCharacter l t : kˣ) : k) := rfl

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizationIsHomogeneous
