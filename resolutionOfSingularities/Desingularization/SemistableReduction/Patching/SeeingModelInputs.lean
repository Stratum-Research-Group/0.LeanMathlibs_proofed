import Desingularization.CubePatching.CubeJoin
import Desingularization.CubePatching.SeeingModelExistence
import Desingularization.CubePatching.CubeExtension
namespace Desingularization.Patching.UniformizationData
open Set
variable {G : Desingularization.Patching.UniformizationData}
namespace CubeExtension

theorem extendsOverCube_of_fillsCube (hc : G.ExtendsOverCubeOfFillJoin) (hG : G.CanGlue) (hS : G.SliceExtension) {D} (hD : G.WallsEmptyAboveDim D) (hP : ∀ i, G.PrincipalizesFamily i)
    (hF : ∀ i k, i + 1 ≤ k → G.FillsCube i k) : ∀ n k, D ≤ k + n → ∀ i, i + 1 ≤ k → G.ExtendsOverCube i k := by
  intro n
  induction n with
  | zero =>
    intro k hk i _ K _ hW B Ξ J _
    obtain rfl := hD K k hk hW
    exact ⟨Ξ, by rw [Desingularization.Patching.UniformizationData.cube_empty]; exact empty_subset _, by rw [Desingularization.Patching.UniformizationData.cubeBoundary_empty]; exact empty_subset _⟩
  | succ n ih =>
    intro k hk i hi
    exact hc hG i k (hP _) (hF i k hi) (Desingularization.Patching.UniformizationData.joinOfExtendsOverCube G hG hS _ _ (ih (k+1) (by omega) (i+1) (by omega)))
end CubeExtension

theorem existsSeeingModelOfInputs (G : Desingularization.Patching.UniformizationData) : G.ExistsPrincipalizingModelOfFillsCube := fun hG hGS hS D hD hC hP hF k =>
  Desingularization.Patching.UniformizationData.existsSeeingModelOfJoin G hG hGS hC (hP 0) k
    (Desingularization.Patching.UniformizationData.joinOfExtendsOverCube G hG hS 0 k (Desingularization.Patching.UniformizationData.CubeExtension.extendsOverCube_of_fillsCube (Desingularization.Patching.UniformizationData.extendsOverCubeOfFillJoin G) hG hS hD hP hF D (k+1) (by omega) 0 (by omega)))
end Desingularization.Patching.UniformizationData
