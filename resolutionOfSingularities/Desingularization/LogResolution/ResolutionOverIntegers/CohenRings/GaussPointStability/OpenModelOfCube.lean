import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorModel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorusQuotientOpenInModel
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 
universe u

variable (k : Type u) [CommRing k] [IsLocalRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.existsOpenModelOfCube_of_modelsDescend (hD1 : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ModelsDescendToTorusQuotient k) (hPush : InvariantMonomialIdeal.BlowupOfInvariantOpenIsOpenInModel k) (hV : VarietyProperties k) (hN : NormalizedBlowupIsVariety k)
    (hO : OpenSubsetIsVariety k) (hIdl : WeightIdealProductIsCoherent k) (hInv : WeightIdealProductIsHomogeneous k) (hCo : WeightIdealProductIsCosupported k) (hTM : ExistsRadiusTorsorModelOfCube k) :
    TorusQuotientIsOpenInModelOfCube k := by
  intro K K' K'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp c₀ H hc₀ hcube
  have hI := hIdl K K' K'' p O V κ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp H
  have hG := hInv K K' K'' p O V κ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp H
  have hC := hCo K K' K'' p O V κ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp H
  have hS := blowupOfWeightIdealProductIsCovered_of_varietyProperties k hV hN hO hIdl hInv K K' K'' p O V κ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp H
  obtain ⟨W, V', N', D', F', Jp, hW, hV'o, hV'ne, hV'inv, hTH, hTO, hJp, hVpo, hGeq, hpull⟩ :=
    hTM K K' K'' p O V κ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp c₀ H hc₀ hcube
  obtain ⟨-, -, -, -, -, -, -, hr, -, -, -, -, -, hne, hinv, -, -, -⟩ := H
  have hQ : F'.IsAdmissibleIdeal Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r) := by
    refine ⟨hI, ?_, ?_⟩
    · rw [hGeq]; exact hG
    · intro R hR; rw [hpull R hR]; exact hC R hR
  have hinv' : F'.G.IsCoveredByHomogeneousCharts Vp := by rw [hGeq]; exact hinv
  obtain ⟨I', hI', hOpen1⟩ := hPush K'' (l + 1) F' Jp Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r) hJp hVpo hne hinv' hQ
  obtain ⟨-, ⟨Jbar, hJbar, hq, -⟩, hquot, -⟩ :=
    hD1 K' K'' l X'.F W V' N' D' r T F' I' hW hV'o hV'ne hV'inv hr hTH hTO hI'
  have hinvS : F'.G.IsCoveredByHomogeneousCharts (normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r)) := by rw [hGeq]; exact hS.2.2
  have h2 := (hquot _ hOpen1 hinvS).1
  rw [hq] at h2
  obtain ⟨J, hJ, rfl⟩ := hW
  obtain ⟨I'', hI'', h3⟩ := hPush K' l X'.F J V' Jbar hJ hV'o hV'ne hV'inv hJbar
  exact ⟨normalizedBlowup X'.F.X I'', ⟨I'', hI'', rfl⟩, BaseRestriction.isOpenSubspace_trans h2 h3⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.torusQuotientIsOpenInModelOfCube_of_existsRadiusTorsorModel (hD1 : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ModelsDescendToTorusQuotient k) (hM : ModelProperties k) (hNb : NormalizedBlowupProperties k) (hV : VarietyProperties k) (hN : NormalizedBlowupIsVariety k)
    (hO : OpenSubsetIsVariety k) (hIdl : WeightIdealProductIsCoherent k) (hInv : WeightIdealProductIsHomogeneous k) (hCo : WeightIdealProductIsCosupported k) (hTM : ExistsRadiusTorsorModelOfCube k) :
    TorusQuotientIsOpenInModelOfCube k :=
  existsOpenModelOfCube_of_modelsDescend k hD1 (RegularLogBlowup.blowupOfInvariantOpenIsOpenInModel_of_modelProperties k hM hNb) hV hN hO hIdl hInv hCo hTM

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
