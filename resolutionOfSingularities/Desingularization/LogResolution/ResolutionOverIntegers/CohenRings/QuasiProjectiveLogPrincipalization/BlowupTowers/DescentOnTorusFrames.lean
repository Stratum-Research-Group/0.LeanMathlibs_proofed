import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.DescentOpen
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TorusFrameHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.RadiusTorsorInvariantChart
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientModelDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.HomogeneousChartQuotientIsChart
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.NormalizedBlowupCharts
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ClosedEmbeddingDescentDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorusFrameDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal IsSncDomain IsRadiusTorsorVariable radiusTorsor dominatingPart descent)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (weightIdealProduct torusQuotient RadiusTorsorHypotheses IsRadiusTorsorFrame)
universe u

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {eb mt : ℕ} {sb : Fin eb → Λ} {tb : Fin mt → Λ} {φb : Λ →+* Λ}

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusTowerExtension.ExtensionPullback in
theorem descentOnTorusFrames_of_stableExtensionOnTorusFrames (hFN : FiniteNormalization Λ) (hTor : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.RadiusTorsorBlowupIsLogRegular Λ p red sb tb φb)
    (hG1 : TorusFrameHypotheses.StableExtensionOnTorusFrames Λ p κ red sb tb φb) : TorusFrameHypotheses.DescentOnTorusFrames Λ p κ red sb tb φb := by
  intro K K₂ _ _ _ _ _ _ _ _ j F F₂ O _ _ _ Vp hOrd hAC hBoundedSeminormsPullback hBE T r₀ VL hr hPr hRad hDom _
  have hD := hOrd.1
  have hv := BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hD
  have hm := BlowupFoundationsOfFrobeniusLift.modelProperties Λ hD hFN
  have hB := BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hD
  have hTO : IsRadiusTorsorFrame (k := Λ) (K := K) (K' := K₂) F F.X F.π (unitIdeal : IdealSheaf Λ K) r₀ T F₂ := hRad
  have hXX : IsOpenSubspace F.X F.X := ⟨subset_rfl, fun _ hR => hv.pt F.var hR⟩
  have hXne : F.X.Nonempty := ⟨⊤, hv.top F.var⟩
  have hself : F.IsBlowupModel F.X := (hm.self F).1
  have hTH : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RadiusTorsorHypotheses F F.X F.π unitIdeal := Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.RadiusTorsorTower.radiusTorsorHypotheses_of_isPrincipalAt (BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hD) hv F hPr
  obtain ⟨⟨Wp, hWp, hVLo⟩, hVLne, hsnc, hVLinv, -⟩ := hDom
  have H : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealProductDescent.TorsorDescentHypotheses F F.X F.X F.π unitIdeal r₀ T F₂ Wp VL :=
    ⟨hself, hXX, hXne, F.inv, hr, hTH, hTO, hWp, hVLo, hVLne, hVLinv⟩
  have hD1' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.baseDescent_of_frobeniusLiftBase Λ hD hFN
  obtain ⟨-, -, hQinv, W', hW', hQW'⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealProductDescent.principal_and_exists_isBlowupModel_torusQuotient hD1'
    (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.quotientOfHomogeneousChartIsChart_of_normalizationFinite Λ hB (BlowupFoundationsOfFrobeniusLift.gradingProperties Λ hD) (BlowupFoundationsOfFrobeniusLift.krullDomainProperty Λ hD) (BlowupFoundationsOfFrobeniusLift.normalizationFinite Λ hD hFN)) hB hv (BlowupFoundationsOfFrobeniusLift.gradingProperties Λ hD)
    (BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hD) hm (BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hD hFN) (BlowupFoundationsOfFrobeniusLift.normalizedBlowupIsVariety Λ hD hFN) H hsnc
  obtain ⟨-, hgQ⟩ := hTor hD K K₂ j ⟨F, hOrd.2.1, hOrd.2.2.1, hPr⟩ F.X F.X F.π unitIdeal r₀ T F₂ Wp VL hself hXX hXne F.inv hr
    hTH hTO hWp hVLo hVLne hVLinv hsnc
  have hIS := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealProductDescent.weightIdealProduct_isAdmissibleIdeal hB hv (BlowupFoundationsOfFrobeniusLift.gradingProperties Λ hD) (BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hD) hm H
  obtain ⟨hWb, hOb, hUne, hUinv, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PointLiftDescent.isBlowupModel_normalizedBlowup_extendByClosure hB hv (BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hD) hm (BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hD hFN) (BlowupFoundationsOfFrobeniusLift.normalizedBlowupCalculus Λ hD hFN)
    hWp hVLo hVLne hVLinv hIS
  have hQne : (descent (K := K) F₂ r₀ VL).Nonempty := by
    obtain ⟨R, hR⟩ := hUne; exact ⟨_, R, hR, rfl⟩
  refine ⟨hgQ, trivial, ?_, ?_⟩
  · exact hG1 K j F O Vp hOrd hAC hBoundedSeminormsPullback hBE _ W' hW' hQW' hQne hQinv (fun R hR => (hgQ R hR).1) trivial
  · intro I hI hLocallyPrincipal R hR
    obtain ⟨Jp, hJp, hJpeq⟩ := hWb
    have hD1 := hD1' K K₂ j F F.X F.X F.π unitIdeal r₀ T F₂ Jp hself hXX hXne F.inv hr hTH hTO hJp
    rw [hJpeq] at hOb
    refine hD1.2.2.2 (normalizedBlowup VL (weightIdealProduct F₂.G r₀)) I hOb hUinv hI.1 ?_ R hR
    intro R' hR'
    obtain ⟨R₁, hR₁, -, -, -, A, -, hR'A, hd⟩ := hR'
    obtain ⟨J0, -, hWeq⟩ := id hWp
    have hR₁W : R₁ ∈ normalizedBlowup F₂.X J0 := hWeq ▸ hVLo.1 hR₁
    obtain ⟨R₀, hR₀, -, -, -, B, -, hR₁B, hd₀⟩ := hR₁W
    obtain ⟨A', m₁, m₂, hTorsorData, hRA', -, -, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealProductDescent.exists_radiusTorsorChart_isUnitIn hTO hR₀
    obtain ⟨R₃, hR₃A, hd₃⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealProductDescent.exists_dominates_comapBase_of_mem_spec hB hRA'
    have hR₃X : R₃ ∈ F.X := hTorsorData.2.2.1 hR₃A
    have hl' : IsLocalSubalgebra R' := (hB.spec_iff.1 hR'A).1
    have hl₁ : IsLocalSubalgebra R₁ := (hB.spec_iff.1 hR₁B).1
    have hP1 : pullToExtension F.X I R₁ = spanIn R₁ (pullToExtension F.X I R₀) :=
      pullToExtension_eq_spanIn_of_dominates hv F.var I hR₃X hd₃ hd₀ (CubeExtension.isLocalSubalgebra_comapBase hl₁)
    have hP' : pullToExtension F.X I R' = spanIn R' (pullToExtension F.X I R₀) :=
      pullToExtension_eq_spanIn_of_dominates hv F.var I hR₃X hd₃ (ToricExtensionRegularity.dominates_trans hd hd₀) (CubeExtension.isLocalSubalgebra_comapBase hl')
    obtain ⟨g, hg⟩ := hLocallyPrincipal R₁ hR₁
    refine ⟨g, ?_⟩
    rw [hP', ← ToricExtensionNormalizedBlowup.spanIn_spanIn_of_le hd.1 (pullToExtension F.X I R₀), ← hP1, hg, ToricExtensionNormalizedBlowup.spanIn_spanIn_of_le hd.1]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
