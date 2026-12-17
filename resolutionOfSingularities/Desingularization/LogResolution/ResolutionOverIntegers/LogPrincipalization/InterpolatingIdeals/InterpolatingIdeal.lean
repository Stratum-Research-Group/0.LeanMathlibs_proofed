import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermBaseDefs
import Desingularization.CubePatching.SeenByAllFunctions
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.Patching Desingularization.Patching.UniformizationData Desingularization.LogResolution.ExistenceOfResolution.FamilyPrincipalization

def IsInterpolatingIdeal (G : Desingularization.Patching.UniformizationData) (i : ℕ) (w : G.L 0) (Ψ : G.LogFunctionIndex 0) : Prop :=
  ∃ sTh : G.Str (i+1), (∀ u, u ∈ G.See sTh (Desingularization.Patching.UniformizationData.pullbackFromZero (i+1) Ψ)) ∧
    ∀ (t : G.Str (i+1)) (K₀ : Set (G.L (i+1))), IsCompact K₀ → (∀ u ∈ K₀, Desingularization.Patching.UniformizationData.SeenByAllFunctions.projToBase (i+1) u ∈ Desingularization.Patching.UniformizationData.levelClass w) →
      K₀ ⊆ G.See t (Desingularization.Patching.UniformizationData.pullbackFromZero (i+1) Ψ) →
      ∃ (α β : ℝ) (XX : G.Str (i+2)), -1 < α ∧ α < β ∧ β < 0 ∧ ∀ u : G.L (i+2), G.pr (i+1) u ∈ K₀ →
        u ∈ G.See XX (Desingularization.Patching.UniformizationData.pullbackFromZero (i+2) Ψ) ∧ (G.lg (G.mu (i+1)) u ≤ α → u ∈ Desingularization.Patching.UniformizationData.equivLocus XX (G.up t)) ∧
        (β ≤ G.lg (G.mu (i+1)) u → u ∈ Desingularization.Patching.UniformizationData.equivLocus XX (G.up sTh))

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
