import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorLiftNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorExtensionTube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorBoundaryPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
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
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra
universe u

variable (k : Type u) [CommRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RadiusTorsorLifts.radiusTorsorLiftMemTubeAndNormEq_of_existsRadiusTorsorFrame [IsLocalRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hgr : GradingProperties k) (hV : VarietyProperties k) (hBaseIsModel : BaseIsModel k)
    (hTo : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t)
    (hRadiusTorsorFrame : ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k)
      (t : Fin mt → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsRadiusTorsorFrame k t) :
    RadiusTorsorLiftMemTubeAndNormEq k := by
  intro K' K'' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ hFrobeniusLiftBase j F F'' Dd r T hT hCy hsc hr hRad P hP c _ hc0 hcv
  have hRadiusTorsorFrameAtBase := hRadiusTorsorFrame p κ red e mt s t φ hFrobeniusLiftBase
  have hIP := FrameOverBase.idealNormPullToExtension k
  have htn := untiltFieldNorm_teichmullerUntilt V hCy P.dist c
  have ht0 : teichmullerUntilt V P.ξ c ≠ 0 := by
    intro h
    rw [h, ((hCy P.ξ P.dist).2.2.2.2.1 0).mpr rfl] at htn
    exact hc0 (V.eq_zero c htn.symm)
  obtain ⟨w, hw⟩ := hTo mt t K' p O V hCy P
  obtain ⟨w'', hw''⟩ := hTo mt t K'' p O V hCy (extendByTranscendental P T hT (teichmullerUntilt V P.ξ c))
  have hres : w''.RestrictsTo w := by
    refine ⟨?_, fun f => ?_⟩
    · rw [hw.1, hw''.1]; exact (comapBase_extensionSubalgebra P T hT _).symm
    · rw [hw.2, hw''.2]; exact (extendByTranscendental_seminorm_algebraMap P T hT _ f).symm
  have hwT : w''.v T = V.v c := by
    rw [hw''.2]
    unfold UntiltPoint.seminorm
    split_ifs with h1
    · show ((untiltFieldNorm V P.ξ (extensionHom P T hT _ ⟨T, h1⟩) : ℝ)) = _
      rw [extensionHom_element, htn]
    · exact absurd (element_mem_extensionSubalgebra P T hT (teichmullerUntilt V P.ξ c)) h1
  have hwt := GaussPoint.mem_boundaryTube_of_mem_untiltTube hw hP
  have hsupp : w''.R ∈ F''.X := by
    rw [hw''.1]; exact extensionSubalgebra_mem_space_of_isBoundaryRadiusTorsor hB hgr hBaseIsModel P T hT ht0 hr hRad hP.1 hP.2.1
  obtain ⟨hD1, ⟨t1, t2, t3, t4, t5, t6⟩, hTO⟩ := hRad
  obtain ⟨F', hF'X, hF'π, -, -, -, -, hF'tube, -⟩ := hRadiusTorsorFrameAtBase K' j F hsc F.X F.X F.π Dd r (hBaseIsModel K' j F)
    (FrameOverBase.isOpenSubspace_self F.var) (FrameOverBase.nonempty_of_isNormalVariety F.var) F.inv hr t1 t2 t3 t4 t5 t6 K'' T hTO.1 hTO.2.1
  have hX : F''.X = F'.X := hTO.2.2.1.trans hF'X.symm
  have hπ'' : ∀ R' ∈ F''.X, F''.π R' = pullToExtension F.X (pullback F.X F.π) R' := hTO.2.2.2.1
  have hinD : idealNorm F.X Dd w = 1 :=
    idealNorm_eq_one_of_one_mem (fun R hR => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeExtensionSubalgebra.subset_of_isCoherentIdeal F.var t2 R hR) hD1 hwt.1.2.2
  have htube' : w'' ∈ F'.tube F'.X := by
    rw [hF'tube]
    refine ⟨hX ▸ hsupp, w, hres, hwt.1, ?_⟩
    rw [hinD, mul_one, hwT, hcv, GaussPoint.untiltIdealNorm_eq_idealNorm hw]
  have htube : w'' ∈ F''.tube F''.X := by
    obtain ⟨h1, h2, R, hR, hc⟩ := htube'
    refine ⟨hX ▸ h1, ?_, R, hX ▸ hR, hc⟩
    rw [hπ'' _ (hX ▸ h1), ← hF'π _ h1]; exact h2
  have hover : ∀ R' ∈ F''.X, IsLocalSubalgebra R' ∧ ∃ R ∈ F.X, Dominates (comapBase R') R := by
    intro R' hR'
    obtain ⟨A, m₁, m₂, hTorsorChart, hRA, -⟩ := WeightIdealProductDescent.exists_radiusTorsorChart_isUnitIn hTO hR'
    obtain ⟨R₃, hR₃, hd⟩ := WeightIdealProductDescent.exists_dominates_comapBase_of_mem_spec hB hRA
    exact ⟨(hB.spec_iff.1 hRA).1, R₃, hTorsorChart.2.2.1 hR₃, hd⟩
  have hpull : ∀ R ∈ F.X, pullback F.X F.π R = F.π R := fun R hR => CoherentIdeal.pullback_self_eq hB hgr hV F.var F.idl hR
  have hpidl : IsCoherentIdeal F.X (pullback F.X F.π) := by
    intro A hA hAX
    obtain ⟨S, h1, h2, h3, h4⟩ := F.idl A hA hAX
    exact ⟨S, h1, h2, h3, fun R hR => (hpull R (hAX hR)).trans (h4 R hR)⟩
  have hnorm : idealNorm F''.X F''.π w'' = idealNorm F.X F.π w := by
    rw [FrameOverBase.idealNorm_congr hπ'' w'',
      hIP K' K'' F.X F''.X (pullback F.X F.π) w'' w F.var hpidl hover
        ⟨_, htube.2.2.choose_spec.1, htube.2.2.choose_spec.2⟩ hres]
    exact FrameOverBase.idealNorm_congr hpull w
  have heq : untiltIdealNorm F''.X F''.π (extendByTranscendental P T hT (teichmullerUntilt V P.ξ c)) = untiltIdealNorm F.X F.π P := by
    rw [GaussPoint.untiltIdealNorm_eq_idealNorm hw'', hnorm, ← GaussPoint.untiltIdealNorm_eq_idealNorm hw]
  refine ⟨GaussPoint.mem_untiltTube_of_mem_boundaryTube hw'' ⟨htube, ?_⟩, heq⟩
  rw [hnorm, ← GaussPoint.untiltIdealNorm_eq_idealNorm hw]
  exact hP.2.2.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RadiusTorsorLifts.existsLiftOfOpenMoveOfRadiusTorsor_of_liftMemTubeAndNormEq [IsLocalRing k] (hLiftMemTubeNormEq : RadiusTorsorLiftMemTubeAndNormEq k) (hTC : RadiusTorsorLiftHasCenterOnBlowup k) (hPi : GaussPoint.BoundaryIdealStable k) : ExistsLiftOfOpenMoveOfRadiusTorsor k := by
  intro K K' K'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ F₀ N l X' X'' Dd r T Wp Vp hH hR P hP Q hQ
  have hT : Transcendental K' T := hR.2.2.1
  obtain ⟨hloc, hAC, hCy, hp, hBO, hBig, -, hr, -⟩ := id hH
  have hPX : P ∈ untiltTube X'.F X'.F.X := hQ.1
  have hQX : Q ∈ untiltTube X'.F X'.F.X := hQ.2.1
  obtain ⟨c, hc0, hcb, hcen⟩ := hTC K K' K'' p O V κ red e mt s t φ F₀ N l X' X'' Dd r T Wp Vp hT hH hR P hP hPX
  have : IsDomain (UntiltRing V P.ξ) := (hCy P.ξ P.dist).2.1
  have : IsDomain (UntiltRing V Q.ξ) := (hCy Q.ξ Q.dist).2.1
  have hπQ : untiltIdealNorm X'.F.X X'.F.π Q = untiltIdealNorm X'.F.X X'.F.π P :=
    (hPi K K' p O V κ red e mt s t φ hloc hAC hCy ⟨F₀, hp.1, hp.2, fun R hR => (hBO.2 R hR).2⟩ N l X' hBO hBig).2.2.2 P hPX Q hQ
  have hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters X'.F t := PrincipalBoundaryIdeal.boundaryContainsParameters_frameOverBase (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hloc) hp.2 X'
  obtain ⟨hP1, hP2⟩ := hLiftMemTubeNormEq K' K'' p O V κ red e mt s t φ hloc l X'.F X''.F Dd r T hT hCy hsc hr hR P hPX c hc0 hcb
  obtain ⟨hQ1, -⟩ := hLiftMemTubeNormEq K' K'' p O V κ red e mt s t φ hloc l X'.F X''.F Dd r T hT hCy hsc hr hR Q hQX c hc0 (hcb.trans hπQ.symm)
  obtain ⟨R, hR', hRc⟩ := hcen
  exact ⟨extendByTranscendental P T hT (teichmullerUntilt V P.ξ c), extendByTranscendental Q T hT (teichmullerUntilt V Q.ξ c), c, untiltPointLiesOver_extendByTranscendental P T hT _, untiltPointLiesOver_extendByTranscendental Q T hT _,
    ⟨hP1.1, hP1.2.1, ⟨R, hR', hRc⟩, hP1.2.2.2⟩, hQ1, isTiltAt_extendByTranscendental_teichmuller P T hT c, isTiltAt_extendByTranscendental_teichmuller Q T hT c, hP2⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RadiusTorsorLifts
