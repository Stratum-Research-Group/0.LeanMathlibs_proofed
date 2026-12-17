import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseComap
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CubeTowerBoundaryIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension

namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.PrincipalBoundaryGermAxioms end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.PrincipalBoundaryGermAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Set
open Classical
universe u

section
variable {k K : Type u} [CommRing k] [HasBoundaryVarietyAxioms k] [Field K] [Algebra k K]
  [FaithfulSMul k K] {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.isPrincipalAt_boundaryIdeal (i : ℕ) : ∀ R₁ ∈ (T.X' i).F.X, IsPrincipalAt (T.X' i).F.π R₁ := by
  have := faithfulSMul_field T i
  intro R₁ hR₁
  obtain ⟨R₀, hR₀, hd₀⟩ := exists_dominates_comapBase T i hR₁
  obtain ⟨B₁, -, hB₁, -⟩ := (HasBoundaryVarietyAxioms.var (k := k)).pt (T.X' i).F.var hR₁
  have hloc : IsLocalSubalgebra (comapBase (K := K) R₁) :=
    isLocalSubalgebra_comapBase (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.isLocalSubalgebra_of_mem_spec (HasBoundaryVarietyAxioms.base (k := k)) hB₁)
  have huniq : ∀ R ∈ B.F.X, Dominates (comapBase (K := K) R₁) R → R = R₀ := fun R hR hd =>
    (HasBoundaryVarietyAxioms.var (k := k)).dom_eq B.F.var hR hR₀ hloc hd hd₀
  obtain ⟨-, g, hg⟩ := B.snc R₀ hR₀
  refine ⟨algebraMap K (T.Kf i) g, ?_⟩
  rw [(T.X' i).piEq R₁ hR₁, ToricExtensionNormalizedBlowup.pullToExtension_eq_of_dominates_unique hR₀ hd₀ huniq hg, Set.image_singleton]
end

section
variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {eb nb : ℕ} (sb : Fin eb → k) (tb : Fin nb → k) (φ : k →+* k)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.monomialAtBoundaryOfMonomialAtOne : MonomialAtBoundaryOfMonomialAtOne k p κ red sb tb φ := by
  intro hR K _ _ _ O _ _ _ V B T _ _ i s w h
  have := hasBoundaryVariety_of_frobeniusLiftBase hR
  have := faithfulSMul_field T i
  exact isSeenMonomiallyAt_boundaryIdeal_of_isPrincipalAt (HasBoundaryVarietyAxioms.valuation_point (k := k)) (HasBoundaryVarietyAxioms.model (k := k)) (T.X' i).F (isPrincipalAt_boundaryIdeal T i)
    (isAdmissibleIdeal_of_isStableOn _ s.2) w.2 h
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms
