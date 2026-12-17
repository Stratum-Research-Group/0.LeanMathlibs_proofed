import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.DescentOpen
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.DescentAtRadiusVariable
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.RadiusTorsorInvariantChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.RadiusTorsorFrameDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientModelDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.HomogeneousChartQuotientIsChart
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.NormalizedBlowupCharts
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ClosedEmbeddingDescentDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal IsSncDomain IsRadiusTorsorVariable radiusTorsor dominatingPart descent)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (weightIdealProduct torusQuotient RadiusTorsorHypotheses IsRadiusTorsorFrame)
universe u

namespace RadiusVariableDescent

variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {e mt : ℕ} (sb : Fin e → k) (t : Fin mt → k) (φ : k →+* k)

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusTowerExtension.ExtensionPullback Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorFrameDescent in
theorem cubeTowerDescentAtTorsorVariable_of_stableExtension (hFN : FiniteNormalization k) (hD2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RadiusTorsorLifts.EquivariantTorusQuotientOfRadiusTorsor k) (hTor : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.RadiusTorsorBlowupIsLogRegular k p red sb t φ)
    (hG1 : StableExtensionAtLevel.HasStableExtensionAtEveryLevel k p κ red sb t φ) : CubeTowerDescentAtTorsorVariable k p κ red sb t φ := by
  intro hBR K _ _ _ O _ _ _ V B T hGA hGV hBO i r₀ D hAC hBoundedSeminormsArePullbacks hBE VL hr hPr hRad hDom hU
  have : FaithfulSMul k (T.Kf i) := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  have : FaithfulSMul k D.K₂ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  have hv := BlowupFoundationsOfFrobeniusLift.varietyProperties k hBR
  have hm := BlowupFoundationsOfFrobeniusLift.modelProperties k hBR hFN
  have hB := BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hBR
  have hTO : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsRadiusTorsorFrame (k := k) (K := T.Kf i) (K' := D.K₂) (T.X' i).F (T.X' i).F.X (T.X' i).F.π
    (unitIdeal : IdealSheaf k (T.Kf i)) r₀ D.Tt D.X2.F := hRad
  have hXX : IsOpenSubspace (T.X' i).F.X (T.X' i).F.X := ⟨subset_rfl, fun _ hR => hv.pt (T.X' i).F.var hR⟩
  have hXne : (T.X' i).F.X.Nonempty := ⟨⊤, hv.top (T.X' i).F.var⟩
  have hself : (T.X' i).F.IsBlowupModel (T.X' i).F.X := (hm.self (T.X' i).F).1
  have hTH : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RadiusTorsorHypotheses (T.X' i).F (T.X' i).F.X (T.X' i).F.π unitIdeal :=
    Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.RadiusTorsorTower.radiusTorsorHypotheses_of_isPrincipalAt (BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hBR) hv (T.X' i).F hPr
  obtain ⟨⟨Wp, hWp, hVLo⟩, hVLne, hsnc, hVLinv, hEqv⟩ := hDom
  have H : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealProductDescent.TorsorDescentHypotheses (T.X' i).F (T.X' i).F.X (T.X' i).F.X (T.X' i).F.π unitIdeal r₀ D.Tt D.X2.F Wp VL :=
    ⟨hself, hXX, hXne, (T.X' i).F.inv, hr, hTH, hTO, hWp, hVLo, hVLne, hVLinv⟩
  have hD1' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.baseDescent_of_frobeniusLiftBase k hBR hFN
  obtain ⟨-, -, hQinv, W', hW', hQW'⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealProductDescent.principal_and_exists_isBlowupModel_torusQuotient hD1'
    (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.quotientOfHomogeneousChartIsChart_of_normalizationFinite k hB (BlowupFoundationsOfFrobeniusLift.gradingProperties k hBR) (BlowupFoundationsOfFrobeniusLift.krullDomainProperty k hBR) (BlowupFoundationsOfFrobeniusLift.normalizationFinite k hBR hFN)) hB hv (BlowupFoundationsOfFrobeniusLift.gradingProperties k hBR)
    (BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hBR) hm (BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties k hBR hFN) (BlowupFoundationsOfFrobeniusLift.normalizedBlowupIsVariety k hBR hFN) H hsnc
  obtain ⟨-, hgQ⟩ := hTor hBR (T.Kf i) D.K₂ i ⟨(T.X' i).F, (T.X' i).pEq.trans hBO.1, BaseBoundaryVariety.boundaryContainsParameters_frameOverBase hB hBO.2.1 (T.X' i), hPr⟩
    (T.X' i).F.X (T.X' i).F.X (T.X' i).F.π unitIdeal r₀ D.Tt D.X2.F Wp VL hself hXX hXne (T.X' i).F.inv hr hTH hTO hWp hVLo
    hVLne hVLinv hsnc
  have hIS := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealProductDescent.weightIdealProduct_isAdmissibleIdeal hB hv (BlowupFoundationsOfFrobeniusLift.gradingProperties k hBR) (BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hBR) hm H
  obtain ⟨hWb, hOb, hUne, hUinv, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PointLiftDescent.isBlowupModel_normalizedBlowup_extendByClosure hB hv (BlowupFoundationsOfFrobeniusLift.valuativePointProperties k hBR) hm (BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties k hBR hFN) (BlowupFoundationsOfFrobeniusLift.normalizedBlowupCalculus k hBR hFN)
    hWp hVLo hVLne hVLinv hIS
  have hQne : (descent (K := T.Kf i) D.X2.F r₀ VL).Nonempty := by
    obtain ⟨R, hR⟩ := hUne; exact ⟨_, R, hR, rfl⟩
  have hvs : D.X2.v = Fin.snoc (fun l => algebraMap (T.Kf i) D.K₂ ((T.X' i).v l)) D.Tt := by
    funext l
    refine Fin.lastCases ?_ (fun l => ?_) l
    · rw [Fin.snoc_last]; exact D.v_last
    · rw [Fin.snoc_castSucc]; exact D.v_cast l
  have hunit : ∀ R ∈ VL, ∃ m₁ m₂ : T.Kf i,
      pullToExtension (T.X' i).F.X (T.X' i).F.π R = spanIn R {algebraMap (T.Kf i) D.K₂ m₁} ∧
      pullToExtension (T.X' i).F.X (unitIdeal : IdealSheaf k (T.Kf i)) R = spanIn R {algebraMap (T.Kf i) D.K₂ m₂} ∧
      IsUnitIn R (algebraMap (T.Kf i) D.K₂ (m₂ / m₁) * D.Tt ^ r₀) := by
    intro R hR
    obtain ⟨f, hf, hu⟩ := hU R hR
    refine ⟨f, 1, hf, ?_, ?_⟩
    · obtain ⟨J0, -, hWeq⟩ := id hWp
      have hRW : R ∈ normalizedBlowup D.X2.F.X J0 := hWeq ▸ hVLo.1 hR
      obtain ⟨R₀, hR₀, -, -, -, B', -, -, hd₀⟩ := hRW
      obtain ⟨A', m₁, m₂, hRadiusTorsorChartData, hRA', -, -, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealProductDescent.exists_radiusTorsorChart_isUnitIn hTO hR₀
      obtain ⟨R₃, hR₃A, hd₃⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealProductDescent.exists_dominates_comapBase_of_mem_spec hB hRA'
      exact pullToExtension_unitIdeal (hRadiusTorsorChartData.2.2.1 hR₃A) (ToricExtensionRegularity.dominates_trans (ToricExtensionRegularity.dominates_comapBase hd₀) hd₃)
    · rw [map_div₀, map_one, one_div, ← div_eq_inv_mul]; exact hu
  have hRadT : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorLiftTube.IsBoundaryRadiusTorsor (T.X' i).F (unitIdeal : IdealSheaf k (T.Kf i)) r₀ D.Tt D.X2.F :=
    ⟨fun R _ => show (1 : T.Kf i) ∈ (R : Set (T.Kf i)) from R.one_mem, hTH, hTO⟩
  have hEqD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V t (some B.N) (T.X' i) (descent (K := T.Kf i) D.X2.F r₀ VL) :=
    hD2 K (T.Kf i) D.K₂ p O V κ red e mt sb t φ hBR hAC hGV.2.2.1 hBoundedSeminormsArePullbacks (BaseBoundaryVariety.baseInvertibleBoundaryVariety hBO) B.N i (T.X' i) D.X2 unitIdeal r₀ D.Tt
      Wp VL ⟨B.N_pos, B.snc⟩ hBE (hGV.2.2.2.2 (i+1) D.K₂ D.X2) hr hvs (hm.self (T.X' i).F).2
      (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isAdmissibleIdeal_unitIdeal hv (BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hBR) (T.X' i).F) hWp hVLo hVLne hVLinv hunit hsnc hEqv hRadT
  refine ⟨hgQ, hEqD, ?_, ?_⟩
  · exact hG1 hBR K O V B T hGA hGV hBO i hAC hBoundedSeminormsArePullbacks hBE _ W' hW' hQW' hQne hQinv (fun R hR => (hgQ R hR).1) hEqD
  · intro I hI hLocallyPrincipal R hR
    obtain ⟨Jp, hJp, hJpeq⟩ := hWb
    have hD1 := hD1' (T.Kf i) D.K₂ i (T.X' i).F (T.X' i).F.X (T.X' i).F.X (T.X' i).F.π unitIdeal r₀ D.Tt D.X2.F Jp
      hself hXX hXne (T.X' i).F.inv hr hTH hTO hJp
    rw [hJpeq] at hOb
    refine hD1.2.2.2 (normalizedBlowup VL (weightIdealProduct D.X2.F.G r₀)) I hOb hUinv hI.1 ?_ R hR
    intro R' hR'
    obtain ⟨R₁, hR₁, -, -, -, A, -, hR'A, hd⟩ := hR'
    obtain ⟨J0, -, hWeq⟩ := id hWp
    have hR₁W : R₁ ∈ normalizedBlowup D.X2.F.X J0 := hWeq ▸ hVLo.1 hR₁
    obtain ⟨R₀, hR₀, -, -, -, B', -, hR₁B, hd₀⟩ := hR₁W
    obtain ⟨A', m₁, m₂, hRadiusTorsorChartData, hRA', -, -, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealProductDescent.exists_radiusTorsorChart_isUnitIn hTO hR₀
    obtain ⟨R₃, hR₃A, hd₃⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealProductDescent.exists_dominates_comapBase_of_mem_spec hB hRA'
    have hR₃X : R₃ ∈ (T.X' i).F.X := hRadiusTorsorChartData.2.2.1 hR₃A
    have hl' : IsLocalSubalgebra R' := (hB.spec_iff.1 hR'A).1
    have hl₁ : IsLocalSubalgebra R₁ := (hB.spec_iff.1 hR₁B).1
    have hP1 : pullToExtension (T.X' i).F.X I R₁ = spanIn R₁ (pullToExtension (T.X' i).F.X I R₀) :=
      pullToExtension_eq_spanIn_of_dominates hv (T.X' i).F.var I hR₃X hd₃ hd₀ (CubeExtension.isLocalSubalgebra_comapBase hl₁)
    have hP' : pullToExtension (T.X' i).F.X I R' = spanIn R' (pullToExtension (T.X' i).F.X I R₀) :=
      pullToExtension_eq_spanIn_of_dominates hv (T.X' i).F.var I hR₃X hd₃ (ToricExtensionRegularity.dominates_trans hd hd₀) (CubeExtension.isLocalSubalgebra_comapBase hl')
    obtain ⟨g, hg⟩ := hLocallyPrincipal R₁ hR₁
    refine ⟨g, ?_⟩
    rw [hP', ← ToricExtensionNormalizedBlowup.spanIn_spanIn_of_le hd.1 (pullToExtension (T.X' i).F.X I R₀), ← hP1, hg, ToricExtensionNormalizedBlowup.spanIn_spanIn_of_le hd.1]

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorFrameDescent in
theorem descentAtRadiusVariable_and_descentOpen_of_radiusTorsor (hFN : FiniteNormalization k) (hD2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RadiusTorsorLifts.EquivariantTorusQuotientOfRadiusTorsor k) (hTor : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.RadiusTorsorBlowupIsLogRegular k p red sb t φ)
    (hG1 : StableExtensionAtLevel.HasStableExtensionAtEveryLevel k p κ red sb t φ) (hRadiusTorsorFrame : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsRadiusTorsorFrame k t) (hD3 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorsorBlowupDescendsToLogBlowup k t) :
    FrobeniusLiftBase k p κ red sb t φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O] [CharP O p]
      [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
      (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation k p κ t V B → IsAdmissibleBase k p t B → ∀ (i r₀ : ℕ) (D : RadiusTorsorTower.RadiusTorsorFrame T i r₀),
      DescentAtRadiusVariable V (T.X' i).F D.X2.F (fun W J => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsStableOn V t (some B.N) (T.X' i) W W J)
        (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V t (some B.N) (T.X' i)) (RadiusTorsorTower.IsTorsorEquivariant D V t) κ t D.Tt r₀ ∧
      Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.DescentOpenOfOpen (T.X' i).F D.X2.F (RadiusTorsorTower.IsTorsorEquivariant D V t) ∧
      Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.DescentOpenInLogBlowup (T.X' i).F D.X2.F (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V t (some B.N) (T.X' i)) := by
  intro hBR K _ _ _ O _ _ _ V B T hGA hGV hBO i r₀ D
  have : FaithfulSMul k (T.Kf i) := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  have : FaithfulSMul k D.K₂ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  exact ⟨cubeTowerDescentAtTorsorVariable_of_stableExtension k p κ red sb t φ hFN hD2 hTor hG1 hBR K O V B T hGA hGV hBO i r₀ D,
    descentOpenOfOpen_of_true (descentOpenOfOpen_of_frobeniusLiftBase hBR hFN (T.X' i).F D.X2.F) _,
    descentOpenInLogBlowup_of_true (descentOpenInLogBlowup_of_existsRadiusTorsorFrame hBR hFN hRadiusTorsorFrame hD3 (T.X' i).F D.X2.F (BaseBoundaryVariety.boundaryContainsParameters_frameOverBase (BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hBR) hBO.2.1 (T.X' i))) _⟩

end RadiusVariableDescent
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
