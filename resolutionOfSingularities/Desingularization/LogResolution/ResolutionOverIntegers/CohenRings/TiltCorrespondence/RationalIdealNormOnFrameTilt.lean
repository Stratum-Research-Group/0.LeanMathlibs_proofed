import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.IdealNormSupremumTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.NormFunctionTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTubes
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable (V : PerfectCompleteValuation p O) {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
  {K Kb : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
  {m : ℕ} {t : Fin m → Λ} {jj : ℕ} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPairWithChartBasis V Λ K kb Kb t jj)
  {red₀ : Λ →+* kb} {e₀ : ℕ} {s₀ : Fin e₀ → Λ} {φ : Λ →+* Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.isRationalIdealNormOnTilt_of_isRationalIdealNormOnFrame (hBd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s₀ t φ) (hAC : MonicPolynomialsHaveRoots V) (hF1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V kb)
    (hOf : SeminormPointLiftsToUntiltPoint Λ t kb p) (hTP : ExistsTiltPointOfTubePoint V kb) (hLU : ExistsChartLiftOfUntiltPoint V Λ K kb Kb hBd)
    (hEveryPointCorrespondsToTilt : ∀ (n : ℕ) (S : Type u) [CommRing S], EveryPointCorrespondsToTilt V n S) (hTPt : ExistsTiltPointOfChartPoint V Λ K kb Kb)
    (hTeichmullerLiftIsChartLift : ∀ (n : ℕ) (S : Type u) [CommRing S], TeichmullerLiftIsChartLift V n S)
    (hCB : ∀ (n : ℕ) (S : Type u) [CommRing S], CorrespondenceIffNearTeichmullerLift V n S)
    (hTL : ∀ (n : ℕ) (S : Type u) [CommRing S], ExistsUniqueTeichmullerLift (p := p) (O := O) n S) (hUL : ExistsUntiltPointOfLiftOfBoundaryParameters V Λ K kb Kb hBd)
    (hBΛ : ChartAxioms Λ) (hVΛ : VarietyProperties Λ) (hIΛ : IdealSheafProperties Λ) (hPΛ : ValuativePointProperties Λ) (hBk : ChartAxioms kb) (hVk : VarietyProperties kb) (hIk : IdealSheafProperties kb)
    (hPk : ValuativePointProperties kb) (hExt : IdealNormGeneratedOnChart Λ) (hGlb : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsIdealOfLocalRootsOfMaxNorm kb) (hTC : RationalIdealNormTransferInChart V Λ K kb Kb hBd)
    (hChartFormOfTilt : ExistsChartFormOfTiltPoint V Λ K kb Kb) {O' : PointSpace Λ K} {Ob : PointSpace kb Kb} (hOC : T.OpensCorrespond O' Ob)
    (G : UntiltPoint V Λ K t → ℝ) (Gb : TiltPoint V kb Kb → ℝ) (M : ℕ)
    (hGb : ∀ P τP, T.Corresponds P τP → Gb τP = G P) (hPi : ∀ P r, T.IsUniformizerNorm P r → r ^ M ≤ G P ∧ G P ≤ 1)
    (hBall : ∀ P Q r, T.IsUniformizerNorm P r → T.InClosedBall P Q r → G Q = G P) : T.IsRationalIdealNormOnFrame O' G → T.IsRationalIdealNormOnTilt Ob Gb := by
  classical
  rintro ⟨d, J, hd, hJi, hJc, hJ⟩
  have hloc := fun (Rb : Subalgebra kb Kb) (hRb : Rb ∈ Ob) (hb : (1 : Kb) ∉ pullback T.Fb.X T.Fb.π Rb) =>
    exists_chart_tilt_pow_eq_iSup_of_pow_eq_idealNorm V T hBd hAC hF1 hOf hLU hEveryPointCorrespondsToTilt hTPt hTeichmullerLiftIsChartLift hCB hTL hUL hBΛ hVΛ hIΛ hPΛ hBk hPk hExt hTC hOC G Gb M hGb hPi hBall hd hJi hJc hJ hRb hb
  have hex : ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.Fb Ob, ∃ τP : TiltPoint V kb Kb, τP.LiesOver w := fun w hw => by
    obtain ⟨hwX, hπ, R, ⟨hRO, -⟩, hc⟩ := id hw
    exact hTP hAC hF1 Kb jj T.Fb w ⟨hwX, hπ, R, hOC.2.1.1 hRO, hc⟩ (fun a ha => localSeminorm_algebraMap_eq_one_of_ne_zero w a ha)
  let G' : LocalSeminorm kb Kb → ℝ := fun w => if h : ∃ τP : TiltPoint V kb Kb, τP.LiesOver w then Gb h.choose else 1
  have huniq : ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.Fb Ob, ∀ τP : TiltPoint V kb Kb, τP.LiesOver w → Gb τP = G' w := by
    intro w hw τP hov
    have hE := hex w hw
    have hG' : G' w = Gb hE.choose := dif_pos hE
    rw [hG']
    have hov2 := hE.choose_spec
    obtain ⟨hwX, hπ, R, ⟨hRO, hRb⟩, hc⟩ := id hw
    obtain ⟨D, hD, hRD, -, d', Tb, hd', -, -, hF⟩ := hloc R hRO hRb
    have hwD : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.Fb (spec D.Rb) := ⟨hwX, hπ, R, ⟨hRD, hRb⟩, hc⟩
    obtain ⟨τ1, h1⟩ := exists_isChartForm_of_mem_boundaryTube V T hBk hVk hIk hChartFormOfTilt hD hwD hov
    obtain ⟨τ2, h2⟩ := exists_isChartForm_of_mem_boundaryTube V T hBk hVk hIk hChartFormOfTilt hD hwD hov2
    have e : Gb τP ^ d' = Gb hE.choose ^ d' := by
      rw [hF τP τ1 h1, hF _ τ2 h2]
      exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_congr _ _ _ (fun f _ => by rw [← hov.2, ← hov2.2])
    exact (pow_left_inj₀ (boundaryMonomial_pow_le_and_pos_of_isChartForm V T hBd hAC hTL hTeichmullerLiftIsChartLift hCB hUL G Gb M hGb hPi hD h1).2.le
      (boundaryMonomial_pow_le_and_pos_of_isChartForm V T hBd hAC hTL hTeichmullerLiftIsChartLift hCB hUL G Gb M hGb hPi hD h2).2.le hd'.ne').1 e
  obtain ⟨db, Jb, hdb, hJbi, hJbc, hJb⟩ := hGlb Kb jj T.Fb Ob G' hOC.2.1
    (fun w hw => by
      obtain ⟨τP, hov⟩ := hex w hw
      rw [← huniq w hw τP hov]
      obtain ⟨hwX, hπ, R, ⟨hRO, hRb⟩, hc⟩ := id hw
      obtain ⟨D, hD, hRD, -⟩ := hloc R hRO hRb
      obtain ⟨τ, hτ⟩ := exists_isChartForm_of_mem_boundaryTube V T hBk hVk hIk hChartFormOfTilt hD ⟨hwX, hπ, R, ⟨hRD, hRb⟩, hc⟩ hov
      exact (boundaryMonomial_pow_le_and_pos_of_isChartForm V T hBd hAC hTL hTeichmullerLiftIsChartLift hCB hUL G Gb M hGb hPi hD hτ).2)
    (fun R hRO hRb => by
      obtain ⟨D, hD, hRD, hsub, d', Tb, hd', hTbA, hcos, hF⟩ := hloc R hRO hRb
      refine ⟨D.Rb, (T.chRb D hD).1, hRD, hsub, d', Tb, hd', hTbA, hcos, fun w hw => ?_⟩
      have hwO : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.Fb Ob := by
        obtain ⟨a, b, R', ⟨h1, h2⟩, h3⟩ := hw; exact ⟨a, b, R', ⟨hsub h1, h2⟩, h3⟩
      obtain ⟨τP, hov⟩ := hex w hwO
      rw [← huniq w hwO τP hov]
      obtain ⟨τ, hτ⟩ := exists_isChartForm_of_mem_boundaryTube V T hBk hVk hIk hChartFormOfTilt hD hw hov
      rw [hF τP τ hτ]; exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_congr _ _ _ (fun f _ => (hov.2 f).symm))
  exact ⟨db, Jb, hdb, hJbi, hJbc, fun τP w hov hw => by rw [huniq w hw τP hov]; exact hJb w hw⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.isRationalIdealNormOnFrame_of_isRationalIdealNormOnTilt (hBd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s₀ t φ) (hAC : MonicPolynomialsHaveRoots V) (hF1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V kb)
    (hOf : SeminormPointLiftsToUntiltPoint Λ t kb p) (hTP : ExistsTiltPointOfTubePoint V kb) (hLU : ExistsChartLiftOfUntiltPoint V Λ K kb Kb hBd)
    (hEveryPointCorrespondsToTilt : ∀ (n : ℕ) (S : Type u) [CommRing S], EveryPointCorrespondsToTilt V n S) (hTPt : ExistsTiltPointOfChartPoint V Λ K kb Kb)
    (hTeichmullerLiftIsChartLift : ∀ (n : ℕ) (S : Type u) [CommRing S], TeichmullerLiftIsChartLift V n S)
    (hCB : ∀ (n : ℕ) (S : Type u) [CommRing S], CorrespondenceIffNearTeichmullerLift V n S)
    (hTL : ∀ (n : ℕ) (S : Type u) [CommRing S], ExistsUniqueTeichmullerLift (p := p) (O := O) n S) (hUL : ExistsUntiltPointOfLiftOfBoundaryParameters V Λ K kb Kb hBd)
    (hBΛ : ChartAxioms Λ) (hVΛ : VarietyProperties Λ) (hIΛ : IdealSheafProperties Λ) (hPΛ : ValuativePointProperties Λ) (hBk : ChartAxioms kb) (hVk : VarietyProperties kb) (hIk : IdealSheafProperties kb)
    (hPk : ValuativePointProperties kb) (hExtb : IdealNormGeneratedOnChart kb) (hGl : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsIdealOfLocalRootsOfMaxNorm Λ) (hTC : RationalIdealNormTransferInChart V Λ K kb Kb hBd)
    (hChartFormOfTilt : ExistsChartFormOfTiltPoint V Λ K kb Kb) {O' : PointSpace Λ K} {Ob : PointSpace kb Kb} (hOC : T.OpensCorrespond O' Ob)
    (G : UntiltPoint V Λ K t → ℝ) (Gb : TiltPoint V kb Kb → ℝ) (M : ℕ)
    (hGb : ∀ P τP, T.Corresponds P τP → Gb τP = G P) (hPi : ∀ P r, T.IsUniformizerNorm P r → r ^ M ≤ G P ∧ G P ≤ 1)
    (hBall : ∀ P Q r, T.IsUniformizerNorm P r → T.InClosedBall P Q r → G Q = G P) : T.IsRationalIdealNormOnTilt Ob Gb → T.IsRationalIdealNormOnFrame O' G := by
  classical
  rintro ⟨db, Jb, hdb, hJi, hJc, hJ⟩
  have hloc := fun (R : Subalgebra Λ K) (hR : R ∈ O') (hb : (1 : K) ∉ pullback T.F.X T.F.π R) =>
    exists_chart_pow_eq_iSup_of_tilt_pow_eq_idealNorm V T hBd hAC hF1 hTP hChartFormOfTilt hTL hTeichmullerLiftIsChartLift hCB hUL hBΛ hPΛ hBk hVk hIk hPk hExtb hTC hOC G Gb M hGb hPi hBall hdb hJi hJc hJ hR hb
  have hex : ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.F O', ∃ P : UntiltPoint V Λ K t, P.LiesOver w := fun w hw => by
    obtain ⟨hwX, hπ, R, ⟨hRO, hRb⟩, hc⟩ := id hw
    obtain ⟨D, hD, hRD⟩ := T.cov R (hOC.1.1 hRO) hRb
    exact exists_untiltPoint_liesOver_of_mem_boundaryTube V T hBd hAC hF1 hOf hBΛ hVΛ hIΛ hD ⟨hwX, hπ, R, ⟨hRD, hRb⟩, hc⟩
  let G' : LocalSeminorm Λ K → ℝ := fun w => if h : ∃ P : UntiltPoint V Λ K t, P.LiesOver w then G h.choose else 1
  have huniq : ∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.F O', ∀ P : UntiltPoint V Λ K t, P.LiesOver w → G P = G' w := by
    intro w hw P hov
    have hE := hex w hw
    have hG' : G' w = G hE.choose := dif_pos hE
    rw [hG']
    have hov2 := hE.choose_spec
    obtain ⟨hwX, hπ, R, ⟨hRO, hRb⟩, hc⟩ := id hw
    obtain ⟨D, hD, hRD, -, d, T', hd, -, -, hF⟩ := hloc R hRO hRb
    have hwD : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.F (spec D.R) := ⟨hwX, hπ, R, ⟨hRD, hRb⟩, hc⟩
    obtain ⟨j1, h1⟩ := exists_isChartLift_of_mem_boundaryTube V T hBd hAC hLU hBΛ hVΛ hIΛ hD hwD hov
    obtain ⟨j2, h2⟩ := exists_isChartLift_of_mem_boundaryTube V T hBd hAC hLU hBΛ hVΛ hIΛ hD hwD hov2
    have e : G P ^ d = G hE.choose ^ d := by
      rw [hF P j1 h1, hF _ j2 h2]
      exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_congr _ _ _ (fun f _ => by rw [← hov.2, ← hov2.2])
    exact (pow_left_inj₀ (uniformizer_pow_le_and_pos_of_isChartLift V T G M hPi hD h1).2.le (uniformizer_pow_le_and_pos_of_isChartLift V T G M hPi hD h2).2.le hd.ne').1 e
  obtain ⟨d, J, hd, hJi', hJc', hJ'⟩ := hGl K jj T.F O' G' hOC.1
    (fun w hw => by
      obtain ⟨P, hov⟩ := hex w hw
      rw [← huniq w hw P hov]
      obtain ⟨hwX, hπ, R, ⟨hRO, hRb⟩, hc⟩ := id hw
      obtain ⟨D, hD, hRD⟩ := T.cov R (hOC.1.1 hRO) hRb
      obtain ⟨j, hj⟩ := exists_isChartLift_of_mem_boundaryTube V T hBd hAC hLU hBΛ hVΛ hIΛ hD ⟨hwX, hπ, R, ⟨hRD, hRb⟩, hc⟩ hov
      exact (uniformizer_pow_le_and_pos_of_isChartLift V T G M hPi hD hj).2)
    (fun R hRO hRb => by
      obtain ⟨D, hD, hRD, hsub, d, T', hd, hTA, hcos, hF⟩ := hloc R hRO hRb
      refine ⟨D.R, (T.chR D hD).1, hRD, hsub, d, T', hd, hTA, hcos, fun w hw => ?_⟩
      have hwO : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.F O' := by
        obtain ⟨a, b, R', ⟨h1, h2⟩, h3⟩ := hw; exact ⟨a, b, R', ⟨hsub h1, h2⟩, h3⟩
      obtain ⟨P, hov⟩ := hex w hwO
      rw [← huniq w hwO P hov]
      obtain ⟨j, hj⟩ := exists_isChartLift_of_mem_boundaryTube V T hBd hAC hLU hBΛ hVΛ hIΛ hD hw hov
      rw [hF P j hj]; exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_congr _ _ _ (fun f _ => (hov.2 f).symm))
  exact ⟨d, J, hd, hJi', hJc', fun P w hov hw => by rw [huniq w hw P hov]; exact hJ' w hw⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.normFunctionTransfer_of_rationalIdealNormTransferInChart (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red₀ : Λ →+* kb} {e₀ m : ℕ} {s₀ : Fin e₀ → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hBd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s₀ t φ) (hF1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V kb) (hOf : SeminormPointLiftsToUntiltPoint Λ t kb p)
    (hTP : ExistsTiltPointOfTubePoint V kb) (hExt : IdealNormGeneratedOnChart Λ) (hExtb : IdealNormGeneratedOnChart kb) (hGl : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsIdealOfLocalRootsOfMaxNorm Λ) (hGlb : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsIdealOfLocalRootsOfMaxNorm kb)
    (hTC : ∀ (K Kb : Type u) [Field K] [Algebra Λ K] [Field Kb] [Algebra kb Kb], RationalIdealNormTransferInChart V Λ K kb Kb hBd)
    (hChartFormOfTilt : ∀ (K Kb : Type u) [Field K] [Algebra Λ K] [Field Kb] [Algebra kb Kb], ExistsChartFormOfTiltPoint V Λ K kb Kb)
    (hLU : ∀ (K Kb : Type u) [Field K] [Algebra Λ K] [Field Kb] [Algebra kb Kb], ExistsChartLiftOfUntiltPoint V Λ K kb Kb hBd)
    (hUL : ∀ (K Kb : Type u) [Field K] [Algebra Λ K] [Field Kb] [Algebra kb Kb], ExistsUntiltPointOfLiftOfBoundaryParameters V Λ K kb Kb hBd)
    (hTPt : ∀ (K Kb : Type u) [Field K] [Algebra Λ K] [Field Kb] [Algebra kb Kb], ExistsTiltPointOfChartPoint V Λ K kb Kb)
    (hEveryPointCorrespondsToTilt : ∀ (n : ℕ) (S : Type u) [CommRing S], EveryPointCorrespondsToTilt V n S)
    (hTeichmullerLiftIsChartLift : ∀ (n : ℕ) (S : Type u) [CommRing S], TeichmullerLiftIsChartLift V n S)
    (hCB : ∀ (n : ℕ) (S : Type u) [CommRing S], CorrespondenceIffNearTeichmullerLift V n S)
    (hTL : ∀ (n : ℕ) (S : Type u) [CommRing S], ExistsUniqueTeichmullerLift (p := p) (O := O) n S)
    (hBΛ : ChartAxioms Λ) (hVΛ : VarietyProperties Λ) (hIΛ : IdealSheafProperties Λ) (hPΛ : ValuativePointProperties Λ)
    (hBk : ChartAxioms kb) (hVk : VarietyProperties kb) (hIk : IdealSheafProperties kb) (hPk : ValuativePointProperties kb) : NormFunctionTransfer V Λ kb hBd := by
  intro hAC K Kb _ _ _ _ _ _ jj T O' Ob G Gb M hOC hGb hPi hBall
  exact ⟨isRationalIdealNormOnTilt_of_isRationalIdealNormOnFrame V T hBd hAC hF1 hOf hTP (hLU K Kb) hEveryPointCorrespondsToTilt (hTPt K Kb) hTeichmullerLiftIsChartLift hCB hTL (hUL K Kb) hBΛ hVΛ hIΛ hPΛ hBk hVk hIk
      hPk hExt hGlb (hTC K Kb) (hChartFormOfTilt K Kb) hOC G Gb M hGb hPi hBall,
    isRationalIdealNormOnFrame_of_isRationalIdealNormOnTilt V T hBd hAC hF1 hOf hTP (hLU K Kb) hEveryPointCorrespondsToTilt (hTPt K Kb) hTeichmullerLiftIsChartLift hCB hTL (hUL K Kb) hBΛ hVΛ hIΛ hPΛ hBk hVk hIk
      hPk hExtb hGl (hTC K Kb) (hChartFormOfTilt K Kb) hOC G Gb M hGb hPi hBall⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
