import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseGermData
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SubfieldRestriction
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JoinAtBaseOfBaseGermJoin
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

variable {k : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : k →+* κ} {e m : ℕ} {s : Fin e → k} {t : Fin m → k} {φ : k →+* k}

theorem space_injective : BaseSphereInclusionInjective k p κ red s t φ := by
  intro _ K _ _ _ _ _ _ _ _ b u₁ u₂ e
  exact Subtype.ext (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereJoinDomOfGermBase.restrictToSubfield_injective b.T.base_bij e)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JoinAtBaseOfBaseGermJoin
