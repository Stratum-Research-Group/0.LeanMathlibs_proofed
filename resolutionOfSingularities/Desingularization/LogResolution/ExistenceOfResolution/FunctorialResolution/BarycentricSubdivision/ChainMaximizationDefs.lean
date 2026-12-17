import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.ChainMaximizationDefs
open scoped BigOperators

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.ChainRepresentationMaximizes : Prop := ∀ (M : Type u) [CommMonoid M], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M → ∀ b : Submonoid M → (M →* Multiplicative ℕ), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsFaceWitness b →
  (∀ u : M →* Multiplicative ℕ, ∃! p, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsDecomposition b u p) → ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
    ∀ (u : M →* Multiplicative ℕ) (T : Finset (Submonoid M)) (t : Submonoid M → ℚ),
      (∀ G ∈ T, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.IsKernelFace G ∧ G ≠ ⊤ ∧ 0 < t G) → (∀ m, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight u m : ℚ) = ∑ G ∈ T, t G * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.weight (b G) m : ℚ)) →
      ∑ G ∈ T, t G * (N : ℚ) ^ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel G ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.atlasOf b).correction N u ∧
        (T ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceChains → ∑ G ∈ T, t G * (N : ℚ) ^ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.faceLabel G < (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.atlasOf b).correction N u)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricSubdivision.ChainMaximizationDefs
