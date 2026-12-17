import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TorusFrameHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorOverSncDomain
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.DominationByMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorBoundaryPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LocalToricStructure
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {eb mt : ℕ} {sb : Fin eb → Λ} {tb : Fin mt → Λ} {φb : Λ →+* Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.normalizedBlowupCompOnRadiusTorsor_of_isLogBlowupTrans (hD : FrobeniusLiftBase Λ p κ red sb tb φb) (hFN : FiniteNormalization Λ) (hLC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.IsLogBlowupTransOfGoodOverBase Λ tb)
    (hRadiusTorsorOverSnc : RadiusTorsorOverSncDomain Λ p κ red sb tb φb) : TorusFrameHypotheses.NormalizedBlowupCompOnRadiusTorsor Λ tb := by
  intro K K₂ _ _ _ _ _ _ _ _ j F F₂ T r₀ V m₀ mm hsc hr hRad hPr hDom hm₀ _ hm₀m _ hmm _ hmmm
  obtain ⟨⟨W, hW, hVW⟩, hne, hinv, hgood⟩ := hRadiusTorsorOverSnc hD K K₂ j F F₂ T r₀ V hsc hr hRad hPr hDom
  obtain ⟨hWv, -, hmod, -, -, -⟩ := (BlowupFoundationsOfFrobeniusLift.modelProperties Λ hD hFN).var hW
  have hVv : IsNormalVariety (radiusTorsor F V r₀ T) := (BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hD).openVar K₂ _ W hWv hVW hne
  have hG : IsGoodOverBase F₂.X F₂.π (radiusTorsor F V r₀ T) :=
    ⟨F₂.var, F₂.idl, hVv, fun R hR => hmod.1 R (hVW.1 hR), fun R hR => (hgood R hR).1⟩
  obtain ⟨m'', h1, h2, h3⟩ := hLC K₂ F₂.X F₂.π (radiusTorsor F V r₀ T) (normalizedBlowup (radiusTorsor F V r₀ T) m₀)
    (normalizedBlowup (normalizedBlowup (radiusTorsor F V r₀ T) m₀) mm) F₂.p F₂.p_prime F₂.p_nonunit F₂.pπ
    (haveI := hD.charZero; Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.boundaryContainsParameters_of_isRadiusTorsorFrame hsc hRad) hG (fun R hR => Or.inl ⟨_, (hgood R hR).2.2⟩) ⟨m₀, hm₀, hm₀m, rfl⟩
    ⟨mm, hmm, hmmm, rfl⟩
  exact ⟨m'', h1, (BlowupFoundationsOfFrobeniusLift.monomialIdealInvariant Λ hD) K₂ (j + 1) F₂ W _ m'' hW hVW hinv (fun R hR => (hgood R hR).1) h1 h2, h2, h3.symm⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
