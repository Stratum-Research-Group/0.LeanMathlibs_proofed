import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.CubeJoining
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.SeeingFromJoining
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.CubeFilling
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.ValuationSpaceTower
open Set
variable {G : ValuationSpaceTower}
namespace CubeBoundaryExtension

theorem extendsFromCubeBoundary_of_cubeExtensionFollows (hc : G.CubeExtensionFollows) (hG : G.GluingProperty) (hS : G.SlicingProperty) {D} (hD : G.EmptyOfWallsGe D) (hP : ∀ i, G.HasCompatibleDominations i)
    (hF : ∀ i k, i + 1 ≤ k → G.FillsCubeNearClass i k) : ∀ n k, D ≤ k + n → ∀ i, i + 1 ≤ k → G.ExtendsFromCubeBoundary i k := by
  intro n
  induction n with
  | zero =>
    intro k hk i _ K _ hW B Ξ J _
    obtain rfl := hD K k hk hW
    exact ⟨Ξ, by rw [cube_empty]; exact empty_subset _, by rw [cubeBoundary_empty]; exact empty_subset _⟩
  | succ n ih =>
    intro k hk i hi
    exact hc hG i k (hP _) (hF i k hi) (joiningFollowsFromCubeExtension G hG hS _ _ (ih (k+1) (by omega) (i+1) (by omega)))
end CubeBoundaryExtension

theorem seeingFollowsFromGeometricInputs (G : ValuationSpaceTower) : G.SeeingFollowsFromGeometricInputs := fun hG hGS hS D hD hC hP hF k =>
  seeingFollowsFromJoining G hG hGS hC (hP 0) k
    (joiningFollowsFromCubeExtension G hG hS 0 k (CubeBoundaryExtension.extendsFromCubeBoundary_of_cubeExtensionFollows (exists_model_cube_fill G) hG hS hD hP hF D (k+1) (by omega) 0 (by omega)))
end Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.ValuationSpaceTower
