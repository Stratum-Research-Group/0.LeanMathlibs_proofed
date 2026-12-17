import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LiftedMoveTorusQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GaussPointExistence
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorLiftTube end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorLiftTube
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RadiusTorsorLifts
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorLiftTube
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra
universe u

section
variable (k : Type u) [CommRing k] [IsLocalRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RadiusTorsorLifts.equivariantTorusQuotientOfRadiusTorsor_of_weightIdeal (hA : IsEquivariantOfStableOnEquivariantBlowup k) (hIdl : WeightIdealProductIsCoherent k) (hInv : WeightIdealProductIsHomogeneous k) (hCo : WeightIdealProductIsCosupported k) (hIl : WeightIdealNormConstOnOpenMoves k)
    (hProd : WeightIdealProductNormConstOfFactors k) (hBlowupCovered : BlowupOfWeightIdealProductIsCovered k) (hUp : BlowupIsLogRegularPrincipal k) (hDown : TorusQuotientIsLogRegularPrincipal k) (hPiD : BoundaryIdealGeneratedByBase k)
    (hL : ExistsLiftOfOpenMoveOfRadiusTorsor k) : EquivariantTorusQuotientOfRadiusTorsor k := by
  intro K K' K'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ hM0 hAC0 hCy0 hSeparableExt F₀ N l X' X'' Dd r T
    Wp Vp hB0 hBE' hBE'' hr0 hv0 hN0 hD0 hWp0 hVp0 hne0 hinv0 hu0 hsnc0 heq0 hR
  have H : TorusDescentHypotheses red s t φ V F₀.toEquivariantBoundaryVariety N l X' X'' X'.F.π Dd r T Wp Vp :=
    ⟨hM0, hAC0, hCy0, ⟨F₀.pe, F₀.algebraMap_mem_boundaryIdeal⟩, hB0, hBE', hBE'', hr0, hv0, hN0, hD0, hWp0, hVp0, hne0, hinv0, hu0, hsnc0, heq0⟩
  have hI := hIdl K K' K'' p O V κ red e mt s t φ F₀.toEquivariantBoundaryVariety N l X' X'' _ Dd r T Wp Vp H
  have hG := hInv K K' K'' p O V κ red e mt s t φ F₀.toEquivariantBoundaryVariety N l X' X'' _ Dd r T Wp Vp H
  have hC := hCo K K' K'' p O V κ red e mt s t φ F₀.toEquivariantBoundaryVariety N l X' X'' _ Dd r T Wp Vp H
  have hStab : IsStableOn V t (some N) X'' Vp Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r) :=
    ⟨hI, hG, hC, fun P hP Q hQ => hProd K K' K'' p O V κ red e mt s t φ F₀.toEquivariantBoundaryVariety N l X' X'' _ Dd r T Wp Vp H P hP Q hQ
      (fun lw hlw => hIl K K' K'' p O V κ red e mt s t φ F₀.toEquivariantBoundaryVariety N l X' X'' _ Dd r T Wp Vp H hSeparableExt lw hlw P hP Q hQ)⟩
  obtain ⟨hop, hne', hinv'⟩ := hBlowupCovered K K' K'' p O V κ red e mt s t φ F₀.toEquivariantBoundaryVariety N l X' X'' _ Dd r T Wp Vp H
  have hU := hUp K K' K'' p O V κ red e mt s t φ F₀.toEquivariantBoundaryVariety N l X' X'' _ Dd r T Wp Vp H
  have hDn := hDown K K' K'' p O V κ red e mt s t φ F₀.toEquivariantBoundaryVariety N l X' X'' _ Dd r T Wp Vp H
  obtain ⟨hM, hAC, hCy, hp, hB, -, -, -, -, -, -, hWp, hVp, -, hinv, -, -, heq⟩ := id H
  have hEq : IsEquivariant V t (some N) X'' (normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r)) :=
    hA K K'' p O V κ red e mt s t φ hM hAC hCy F₀ (some N) (l + 1) X'' hB Wp Vp (normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r)) (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r)
      hWp hVp hinv heq ⟨hI, hG, hC⟩ hop hne' hinv' (fun R hR => (hU R hR).1)
      ⟨hI, hG, hC, fun P hP Q hQ => hStab.2.2.2 P (WeightIdealValueSet.untiltTube_normalizedBlowup_subset _ _ _ hP) Q hQ⟩
  exact BaseRestriction.equivariant_torusQuotient_of_lifts H (hL K K' K'' p O V κ red e mt s t φ F₀.toEquivariantBoundaryVariety N l X' X'' Dd r T Wp Vp H hR)
    (hPiD K K' K'' p O V κ red e mt s t φ F₀.toEquivariantBoundaryVariety N l X' X'' _ Dd r T Wp Vp H) hEq (fun R hR => (hDn R hR).1)
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RadiusTorsorLifts
