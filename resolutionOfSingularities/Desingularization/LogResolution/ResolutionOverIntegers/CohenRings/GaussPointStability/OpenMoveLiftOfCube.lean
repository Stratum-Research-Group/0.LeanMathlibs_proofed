import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.CubeLiftCenter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GaussPointExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.CubeExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.CubeLiftCenterOnBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantTorusQuotient
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 
universe u

variable (k : Type u) [CommRing k] [IsLocalRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.existsLiftOfOpenMoveOfCube_of_cubeExtensionMemTube (hCubeExtensionMemTube : CubeExtensionMemTube k) (hTC : CubeLiftHasCenterOnBlowup k) (hPi : GaussPoint.BoundaryIdealStable k) :
    ExistsLiftOfOpenMoveOfCube k := by
  intro K K' K'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp c₀ hH hc₀ hcube
    P hP Q hQ
  have hT : Transcendental K' T := hcube.1
  obtain ⟨hloc, hAC, hCy, hp, hBO, hBig, -⟩ := id hH
  have hPX : P ∈ untiltTube X'.F X'.F.X := hQ.1
  have hQX : Q ∈ untiltTube X'.F X'.F.X := hQ.2.1
  obtain ⟨c, hc0, hcb, hcen⟩ :=
    hTC K K' K'' p O V κ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp c₀ hT hH hc₀ hcube P hP hPX
  have : IsDomain (UntiltRing V P.ξ) := (hCy P.ξ P.dist).2.1
  have : IsDomain (UntiltRing V Q.ξ) := (hCy Q.ξ Q.dist).2.1
  have hπQ : untiltIdealNorm X'.F.X X'.F.π Q = untiltIdealNorm X'.F.X X'.F.π P :=
    (hPi K K' p O V κ red e mt s t φ hloc hAC hCy ⟨F₀, hp.1, hp.2, fun R hR => (hBO.2 R hR).2⟩ N l X' hBO hBig).2.2.2 P hPX Q hQ
  obtain ⟨hP1, hP2⟩ := hCubeExtensionMemTube K' K'' p O V mt t l X'.F X''.F c₀ T hT hCy hc₀ hcube P hPX c hc0 hcb
  obtain ⟨hQ1, -⟩ := hCubeExtensionMemTube K' K'' p O V mt t l X'.F X''.F c₀ T hT hCy hc₀ hcube Q hQX c hc0 (hπQ ▸ hcb)
  obtain ⟨R, hR, hRc⟩ := hcen
  exact ⟨extendByTranscendental P T hT (teichmullerUntilt V P.ξ c), extendByTranscendental Q T hT (teichmullerUntilt V Q.ξ c), c, untiltPointLiesOver_extendByTranscendental P T hT _, untiltPointLiesOver_extendByTranscendental Q T hT _,
    ⟨hP1.1, hP1.2.1, ⟨R, hR, hRc⟩, hP1.2.2.2⟩, hQ1, isTiltAt_extendByTranscendental_teichmuller P T hT c, isTiltAt_extendByTranscendental_teichmuller Q T hT c, hP2⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra
