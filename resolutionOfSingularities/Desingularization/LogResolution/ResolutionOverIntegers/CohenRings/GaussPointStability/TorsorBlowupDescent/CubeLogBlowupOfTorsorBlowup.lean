import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.CubeLogRegular
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.CubeLogBlowupDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorMonomialDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ]

theorem cubeLogBlowupDescends_of_torsorBlowupDescends (hD3 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.TorsorBlowupDescendsToLogBlowup Λ)
    (hRadiusTorsorFrame : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.ForallFrobeniusLiftBase Λ (fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsRadiusTorsorFrame Λ t))
    (hLC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.ForallFrobeniusLiftBase Λ (fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsNormalizedBlowupCompEq Λ t))
    (hTorsorMonomialBlowupOfCube : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.ForallFrobeniusLiftBase Λ (fun _ t => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.ExistsTorsorMonomialBlowupOfCube Λ t)) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.CubeLogBlowupDescends Λ := by
  intro p _ κ _ _ red ee mt sb t ph hB hpu K K' _ _ _ _ _ _ _ _ j F μ F' I U mq mm0 mm hcube hleaf hgen hmm0 hlev hmm
  obtain ⟨m0, W, Nn, Dd, hm0, hW, hVtW, hne, hinv, hgood, htors, hrest⟩ :=
    hTorsorMonomialBlowupOfCube p κ red ee mt sb t ph hB hpu K K' j F.toEquivariantBoundaryVariety F.algebraMap_mem_boundaryIdeal μ F' I U mq mm0 mm hcube hleaf hgen hmm0 hlev hmm
  have hr : 0 < mq.num.D * mq.den.D := Nat.mul_pos mq.num.pos mq.den.pos
  by_cases hVp : (Slices.unitLocus F.toEquivariantBoundaryVariety (normalizedBlowup (normalizedBlowup (cube U (pullback F.X F.π) 1 μ) mm0) mm) mq μ).Nonempty
  swap
  · refine ⟨m0, hm0, ?_⟩
    rintro x ⟨R', ⟨R, hR, -⟩, rfl⟩
    exact absurd ⟨R, hR⟩ hVp
  obtain ⟨hμt, hμa, -, -, -, hup', hμd'⟩ := hcube
  obtain ⟨Fp, hX, hπ, hp, hup, hTd, hunit, -, -⟩ :=
    hRadiusTorsorFrame p κ red ee mt sb t ph hB hpu K j F.toEquivariantBoundaryVariety F.algebraMap_mem_boundaryIdeal W (normalizedBlowup U m0) Nn Dd (mq.num.D * mq.den.D) hW hVtW hne hinv hr
      htors.1 htors.2.1 htors.2.2.1 htors.2.2.2.1 htors.2.2.2.2.1 htors.2.2.2.2.2 K' μ hμt hμa
  have hTor : IsRadiusTorsorFrame F.toEquivariantBoundaryVariety (normalizedBlowup U m0) Nn Dd (mq.num.D * mq.den.D) μ Fp :=
    ⟨hμt, hμa, hX, hπ, hp, hup, hTd, fun A m₁ m₂ h => (hunit A m₁ m₂ h).1⟩
  obtain ⟨mp, Vp, hmpI, hmpInv, hmpM, hVpO, hVpne, hVpinv, hsub⟩ := hrest Fp hTor hVp
  obtain ⟨-, -, m2, A, hm2I, hm2Inv, hm2M, hAO, hAq⟩ :=
    hD3 p κ red ee mt sb t ph hB hpu K K' j F W (normalizedBlowup U m0) Nn Dd (mq.num.D * mq.den.D) μ Fp Vp mp hW hVtW hne hinv
      hgood hr htors hTor hmpI hmpInv hmpM hVpO hVpne hVpinv
  obtain ⟨m'', hm''I, hm''M, hnbl, hinv''⟩ :=
    hLC p κ red ee mt sb t ph hB hpu K j F.toEquivariantBoundaryVariety F.algebraMap_mem_boundaryIdeal (normalizedBlowup F.X I) U m0 m2 ⟨I, hleaf.1, rfl⟩ hleaf.2.1
      (fun R hR => (hleaf.2.2.2.2 R hR).1) hm0.1 hm0.2.2 hm2I hm2M
  refine ⟨m'', ⟨hm''I, hinv'' hleaf.2.2.2.1 hm0.2.1 hm2Inv, hm''M⟩, ?_⟩
  have hG : Fp.G = F'.G := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.ExtendedTorusGrading.torusGrading_eq_of_extends_of_transcendental hup hTd hup' hμd' hμt hμa
  rw [hnbl, ← hG]
  calc torusQuotient (K := K) (normalizedBlowup (Slices.unitLocus F.toEquivariantBoundaryVariety (normalizedBlowup (normalizedBlowup (cube U (pullback F.X F.π) 1 μ) mm0) mm) mq μ)
          (weightIdealProduct Fp.G (mq.num.D * mq.den.D)))
      ⊆ torusQuotient (K := K) (normalizedBlowup Vp (weightIdealProduct Fp.G (mq.num.D * mq.den.D))) :=
        Set.image_mono (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.ExtendedTorusGrading.normalizedBlowup_mono _ hsub)
    _ = A := hAq
    _ ⊆ normalizedBlowup (normalizedBlowup U m0) m2 := hAO.1

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
