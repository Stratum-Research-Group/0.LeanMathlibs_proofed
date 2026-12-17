import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BaseInvertibleBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.FrobeniusLiftBaseDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.FrameOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LocalTorusFrameDescent
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.ToricTorusFrameDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal IsSncDomain IsRadiusTorsorVariable radiusTorsor dominatingPart descent)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (weightIdealProduct torusQuotient RadiusTorsorHypotheses IsRadiusTorsorFrame)
universe u

namespace RadiusVariableDescent

variable {k : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : k →+* κ} {e mt : ℕ} {sb : Fin e → k} {t : Fin mt → k} {φ : k →+* k}

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusTowerExtension.NormalizedBlowupMonotonicity in
theorem descentOpenOfOpen_of_frobeniusLiftBase (hBR : FrobeniusLiftBase k p κ red sb t φ) (hFN : FiniteNormalization k) {K K₂ : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]
    [Field K₂] [Algebra k K₂] [FaithfulSMul k K₂] [Algebra K K₂] [IsScalarTower k K K₂] {j : ℕ} (F : EquivariantBoundaryVariety k K j)
    (F₂ : EquivariantBoundaryVariety k K₂ (j + 1)) :
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.DescentOpenOfOpen F F₂ (fun _ => True) := by
  intro T r₀ V₁ O' hr hPr hRad hDom _ hO'V₁ hO'inv
  have hqsub : descent (K := K) F₂ r₀ O' ⊆ descent (K := K) F₂ r₀ V₁ :=
    Set.image_mono (normalizedBlowup_mono hO'V₁.1 _)
  rcases O'.eq_empty_or_nonempty with hO'e | hO'ne
  · subst hO'e
    have h0 : descent (K := K) F₂ r₀ (∅ : PointSpace k K₂) = ∅ := by
      unfold descent torusQuotient; rw [normalizedBlowup_empty, Set.image_empty]
    rw [h0]
    exact ⟨Set.empty_subset _, fun R h => h.elim⟩
  obtain ⟨⟨W, hW, hV₁W⟩, -, -, -, -⟩ := hDom
  have hO'W : IsOpenSubspace O' W := isOpenSubspace_trans hO'V₁ hV₁W
  have hXX : IsOpenSubspace F.X F.X := Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.RadiusTorsorTower.isOpenSubspace_self (BlowupFoundationsOfFrobeniusLift.varietyProperties k hBR) F.var
  have hself : F.IsBlowupModel F.X := ((BlowupFoundationsOfFrobeniusLift.modelProperties k hBR hFN).self F).1
  have hTH : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RadiusTorsorHypotheses F F.X F.π unitIdeal := Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.RadiusTorsorTower.radiusTorsorHypotheses_of_isPrincipalAt (BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hBR) (BlowupFoundationsOfFrobeniusLift.varietyProperties k hBR) F hPr
  have H : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealProductDescent.TorsorDescentHypotheses F F.X F.X F.π unitIdeal r₀ T F₂ W O' :=
    ⟨hself, hXX, ⟨⊤, (BlowupFoundationsOfFrobeniusLift.varietyProperties k hBR).top F.var⟩, F.inv, hr, hTH, hRad, hW, hO'W, hO'ne, hO'inv⟩
  have hIS : F₂.IsAdmissibleIdeal O' (weightIdealProduct F₂.G r₀) :=
    Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealProductDescent.weightIdealProduct_isAdmissibleIdeal (BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hBR) (BlowupFoundationsOfFrobeniusLift.varietyProperties k hBR) (BlowupFoundationsOfFrobeniusLift.gradingProperties k hBR) (BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hBR) (BlowupFoundationsOfFrobeniusLift.modelProperties k hBR hFN) H
  obtain ⟨hWm, hop, -, hinv, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PointLiftDescent.isBlowupModel_normalizedBlowup_extendByClosure (BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hBR) (BlowupFoundationsOfFrobeniusLift.varietyProperties k hBR) (BlowupFoundationsOfFrobeniusLift.valuativePointProperties k hBR) (BlowupFoundationsOfFrobeniusLift.modelProperties k hBR hFN)
    (BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties k hBR hFN) (BlowupFoundationsOfFrobeniusLift.normalizedBlowupCalculus k hBR hFN) hW hO'W hO'ne hO'inv hIS
  obtain ⟨Jp, hJp, hJeq⟩ := hWm
  rw [hJeq] at hop
  have hD1 := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.baseDescent_of_frobeniusLiftBase k hBR hFN K K₂ j F F.X F.X F.π unitIdeal r₀ T F₂ Jp hself hXX ⟨⊤, (BlowupFoundationsOfFrobeniusLift.varietyProperties k hBR).top F.var⟩ F.inv hr hTH
    hRad hJp).2.2.1 _ hop hinv
  exact ⟨hqsub, hD1.1.2⟩

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusTowerExtension.TorusGrading Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution in
theorem descentOpenInLogBlowup_of_existsRadiusTorsorFrame (hBR : FrobeniusLiftBase k p κ red sb t φ) (hFN : FiniteNormalization k) (hRadiusTorsorFrame : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsRadiusTorsorFrame k t)
    (hD3 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorsorBlowupDescendsToLogBlowup k t) {K K₂ : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]
    [Field K₂] [Algebra k K₂] [FaithfulSMul k K₂] [Algebra K K₂] [IsScalarTower k K K₂] {j : ℕ} (F : EquivariantBoundaryVariety k K j)
    (F₂ : EquivariantBoundaryVariety k K₂ (j + 1)) (hsc : BoundaryContainsParameters F t) :
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.DescentOpenInLogBlowup F F₂ (fun _ => True) := by
  intro V T r₀ m O' hDom hPr hr hRad hmI hmInv hmMono hsnc hO' hO'ne hO'inv
  have hb : ChartAxioms k := BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hBR
  have hgr : GradingProperties k := BlowupFoundationsOfFrobeniusLift.gradingProperties k hBR
  have hv : VarietyProperties k := BlowupFoundationsOfFrobeniusLift.varietyProperties k hBR
  have hm : ModelProperties k := BlowupFoundationsOfFrobeniusLift.modelProperties k hBR hFN
  have hk : KrullDomainProperty k := BlowupFoundationsOfFrobeniusLift.krullDomainProperty k hBR
  have hnf : NormalizationFinite k := BlowupFoundationsOfFrobeniusLift.normalizationFinite k hBR hFN
  have hI : IdealSheafProperties k := BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hBR
  have hN : NormalizedBlowupProperties k := BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties k hBR hFN
  obtain ⟨⟨W, ⟨J, hJ, rfl⟩, hVo⟩, hVne, hVsnc, hVinv, -⟩ := hDom
  obtain ⟨hW, hVW, -, -, -, hNI, hDI, hNinv, hDinv, hND, hgen⟩ :=
    TorsorChart.torsorHypotheses_of_isOpenSubspace_normalizedBlowup hb hv hm hI hN F hJ hPr hVo hVne hVinv hr
  have hRad' := hRad
  obtain ⟨hTt, hTK, -⟩ := hRad'
  obtain ⟨F', hX', hπ', hp', hup', hT', hch', -, -⟩ := hRadiusTorsorFrame K j F hsc (normalizedBlowup F.X J) V (frameBoundaryIdeal F) unitIdeal r₀ hW hVW hVne hVinv
    hr hNI hDI hNinv hDinv hND hgen K₂ T hTt hTK
  have hTor' : IsRadiusTorsorFrame F V (frameBoundaryIdeal F) unitIdeal r₀ T F' :=
    ⟨hTt, hTK, hX', hπ', hp', hup', hT', fun A m₁ m₂ hD => (hch' A m₁ m₂ hD).1⟩
  have hG : F'.G = F₂.G := torusGrading_ext ((TorsorChart.grading_piece_eq_of_isTorsorOf hTor').trans (TorsorChart.grading_piece_eq_of_isTorsorOf hRad).symm)
  have hmono' : ∀ R' ∈ F'.X, IsMonomialIdealAt F'.π m R' := by
    intro R' hR'
    have hR'' : R' ∈ radiusTorsor F V r₀ T := by rw [hX'] at hR'; exact hR'
    have he : F'.π R' = frameBoundaryIdeal F₂ R' :=
      (hπ' R' hR').trans (pullToExtension_pullback_eq_frameBoundaryIdeal hb hgr hv hm hk hnf hI hN F F₂ hJ hPr hVo hVne hVinv hr hRad hR'')
    have h1 := hmMono R' hR''
    unfold IsMonomialIdealAt boundaryMonoid at h1 ⊢
    rw [he]; exact h1
  obtain ⟨-, -, m', A, hm'I, hm'inv, hm'mono, hA, hq⟩ := hD3 K K₂ j F hsc hPr (normalizedBlowup F.X J) V (frameBoundaryIdeal F) unitIdeal r₀ T F' O' m
    hW hVW hVne hVinv hVsnc hr ⟨hNI, hDI, hNinv, hDinv, hND, hgen⟩ hTor' (by rw [hX']; exact hmI)
    (by rw [hG, hX']; exact hmInv) hmono' (by rw [hX']; exact hO') hO'ne (by rw [hG]; exact hO'inv)
  refine ⟨m', hm'I, hm'inv, hm'mono, ?_⟩
  show IsOpenSubspace (torusQuotient (K := K) (normalizedBlowup O' (weightIdealProduct F₂.G r₀))) (normalizedBlowup V m')
  rw [← hG, hq]; exact hA

end RadiusVariableDescent
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
