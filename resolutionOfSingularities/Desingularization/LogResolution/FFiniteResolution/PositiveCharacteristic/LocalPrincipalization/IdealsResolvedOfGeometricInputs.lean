import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.JoinAcrossWall
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.IdealsResolvedOnWalls
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.CubeBoundaryExtension
namespace Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ValuationSpaceTower
open Set
variable {G : ValuationSpaceTower}
namespace CubeBoundaryExtension

theorem cubeBoundaryExtension_of_fillsCubeNearClass (hc : G.CubeBoundaryExtensionOfFill) (hG : G.GluingProperty) (hS : G.SliceGluing) {D} (hD : G.WallsEmptyOfDimLe D) (hP : ∀ i, G.ResolutionFamilyProperty i)
    (hF : ∀ i k, i + 2 ≤ k → G.FillsCubeNearClass i k) : ∀ n k, D ≤ k + n → ∀ i, i + 2 ≤ k → G.CubeBoundaryExtension i k := by
  intro n
  induction n with
  | zero =>
    intro k hk i _ K _ hW B Ξ J _
    obtain rfl := hD K k hk hW
    exact ⟨Ξ, by rw [cube_empty]; exact empty_subset _, by rw [cubeBoundary_empty]; exact empty_subset _⟩
  | succ n ih =>
    intro k hk i hi
    exact hc hG i k (hP _) (hF i k hi) (joinOfCubeBoundaryExtension G hG hS _ _ (ih (k+1) (by omega) (i+1) (by omega)))
end CubeBoundaryExtension

theorem idealsResolvedOfGeometricInputs (G : ValuationSpaceTower) : G.IdealsResolvedOfGeometricInputs := fun hG hGS hS D hD hC hP hF k hk =>
  idealsResolvedOfJoin G hG hGS hC (hP 0) k hk
    (joinOfCubeBoundaryExtension G hG hS 0 k (CubeBoundaryExtension.cubeBoundaryExtension_of_fillsCubeNearClass (cubeBoundaryExtensionOfFill G) hG hS hD hP hF D (k+1) (by omega) 0 (by omega)))
end Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ValuationSpaceTower
