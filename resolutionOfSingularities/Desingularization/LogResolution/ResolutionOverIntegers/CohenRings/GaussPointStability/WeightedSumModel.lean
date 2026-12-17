import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LocalGermProperty
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.StableModelGluing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.TorusDescentFrobeniusLift
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryMonoidSpan
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermBaseDefs
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularLocalStatement
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialAtPoint Submodule
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem principal_pullback_of_dominates (hV : VarietyProperties k) (hIs : IdealSheafProperties k) [FaithfulSMul k K] {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : CubeTower B.F) (i : ℕ)
    [FaithfulSMul k (T.Kf i)] {R₀ R : Subalgebra k (T.Kf i)} (h0 : R₀ ∈ (T.X' i).F.X) (hl0 : IsLocalSubalgebra R₀)
    (hl : IsLocalSubalgebra R) (d : Dominates R R₀) : IsPrincipalAt (pullback (T.X' i).F.X (T.X' i).F.π) R := by
  rw [IsPrincipalAt, hIs.pull_at (T.X' i).F.var h0 hl d, (T.X' i).piEq R₀ h0]
  obtain ⟨g, hg⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorusQuotientPullbackPrincipal.exists_pullToExtension_eq_spanIn_singleton hV B.F.var (fun R hR => (B.snc R hR).2) (CubeExtension.isLocalSubalgebra_comapBase hl0)
  exact ⟨g, by rw [hg, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RatioLevelIdeal.spanIn_spanIn_of_le d.1]⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularLocalStatement
