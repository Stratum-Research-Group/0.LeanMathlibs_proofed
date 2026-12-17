import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantClosure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.OpenMoveNearCenter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantBlowupStability
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.OpenMoveSeminorms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PrincipalTorusQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.EquivariantLogBlowup
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 
universe u

namespace BoundaryIdealPrincipal
end BoundaryIdealPrincipal

section
variable (k : Type u) [CommRing k]
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveCenter Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IntegralClosureIdealNorm Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealPrincipal

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.openMovePreservesMonomialsOnBlowupOverBase_of_openMoves [IsLocalRing k] (hA : OpenMovesHaveSameCenterAndMonomialNorm k) (hi : IdealSheafProperties k)
    (hp : ValuativePointProperties k) (hm : ModelProperties k) (ht : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t) : OpenMovePreservesMonomialsOnBlowupOverBase k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mt sB t φB hBlowupModel hAC hCy F₀ N? l X' hBo W U m hW hU hInvU hEq hmI hmV hmM P Q R'
    hQ hR' hc'
  have hWv : IsNormalVariety W := (hm.var hW).1
  have hUo : IsOpenSubspace U U := ⟨subset_rfl, hU.2⟩
  have hmQ : X'.F.IsAdmissibleIdeal U m := ⟨hmI, hmV, isCosupportedIn_of_isMonomialIdealAt hi hUo hmI hmM⟩
  obtain ⟨R, hR, hcR⟩ := NormalizedBlowupCenterSeminorm.exists_isCenter_of_mem_normalizedBlowup hR' hc'
  have hPU : P ∈ untiltTube (V := V) (t := t) X'.F U := ⟨hQ.1.1, hQ.1.2.1, ⟨R, hR, hcR⟩, hQ.1.2.2.2⟩
  have hst : ∀ Q', IsMove N? X' P Q' true → untiltIdealNorm U m Q' = untiltIdealNorm U m P := by
    intro Q' hQ'
    obtain ⟨R0, hR0, ⟨hcP, hcQ, -⟩, hmono⟩ := hEq.2 P hPU Q' hQ'
    obtain ⟨wP, hwP⟩ := ht mt t K' p O V hCy P
    obtain ⟨wQ, hwQ⟩ := ht mt t K' p O V hCy Q'
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveCenter.untiltIdealNorm_eq_idealNorm hwP, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveCenter.untiltIdealNorm_eq_idealNorm hwQ]
    refine idealNorm_eq_of_isMonomialIdealAt hi hp hWv hU hmI hmM hR0 ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveCenter.isCenter_iff_isCenteredAt hwP R0).1 hcP) ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveCenter.isCenter_iff_isCenteredAt hwQ R0).1 hcQ) ?_
    intro g hg
    rw [hwP.2, hwQ.2]
    exact hmono g hg
  exact hA K K' p O V κ red eB mt sB t φB hBlowupModel hAC hCy F₀ N? l X' hBo U m (Or.inr ⟨W, hW, hU, hInvU, hEq⟩) hmQ P R' hQ.1 hR' hc' hst Q hQ

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
