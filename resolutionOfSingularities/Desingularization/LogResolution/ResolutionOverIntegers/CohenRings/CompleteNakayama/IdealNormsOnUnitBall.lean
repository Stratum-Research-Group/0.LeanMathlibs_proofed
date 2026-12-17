import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.UnitBallCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.UnitBallCorrespondenceOnChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.CenteredPointCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.BoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftOfUntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftOfTiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPointOfChartPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TeichmullerLift
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.CenteredSeminormOnNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.CosupportedIdealNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem idealNormsOnUnitBallEqTilt_of_unitBallCorrespondence (V : PerfectCompleteValuation p O) (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p]
    {red₀ : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red₀ s t φ)
    (hBall : UnitBallCorrespondenceInTiltPair V Λ κ hB)
    (hEveryPointCorrespondsToTilt : ∀ (n : ℕ) (S : Type u) [CommRing S], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.EveryPointCorrespondsToTilt V n S)
    (hCB : ∀ (n : ℕ) (S : Type u) [CommRing S], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceIffNearTeichmullerLift V n S)
    (hUL : ∀ (K Kb : Type u) [Field K] [Algebra Λ K] [Field Kb] [Algebra κ Kb], ExistsUntiltPointOfLiftOfBoundaryParameters V Λ K κ Kb hB)
    (hBΛ : ChartAxioms Λ) (hVΛ : VarietyProperties Λ) (hIΛ : IdealSheafProperties Λ) (hPΛ : ValuativePointProperties Λ) (hPk : ValuativePointProperties κ) : IdealNormsOnUnitBallEqTilt V Λ κ hB := by
  intro hAC hF1 K Kb _ _ _ _ _ _ jj T O' Ob J J' Jb Jb' hCoh hM hPo hM' P τP R hCorr hR h1 hsnc
  have hTL : ∀ (n : ℕ) (S : Type u) [CommRing S], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUniqueTeichmullerLift (p := p) (O := O) n S :=
    fun n S _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsUniqueTeichmullerLift n S
  have hTeichmullerLiftIsChartLift : ∀ (n : ℕ) (S : Type u) [CommRing S], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TeichmullerLiftIsChartLift V n S :=
    fun n S _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.teichmullerLiftIsChartLift V n S
  have hTPt := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsTiltPointOfChartPoint V Λ K κ Kb
  have hO : IsOpenSubspace O' T.F.X := hM.1.1
  have hOb : IsOpenSubspace Ob T.Fb.X := hM.1.2.1
  obtain ⟨hRn, wP, hPw, hwc⟩ := id hR
  obtain ⟨R₁, hR₁, hdom⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.exists_dominates_of_mem_normalizedBlowup hRn
  have hc₁ : wP.IsCentredAt R₁ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts.isCentredAt_of_dominates hwc hdom
  obtain ⟨D0, hD0, hc0⟩ := id hCorr
  obtain ⟨j0, τ0, hj0, hτ0, -⟩ := id hc0
  obtain ⟨wbP, hτwP⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_liesOver_of_seminorm_le_one V τP (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_algebraMap_le_one_of_isChartForm V D0 τP τ0 hτ0)
  obtain ⟨Rb₀, hRb₀, hcb₀⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryHomeomorphismCoherent.exists_isCentredAt_of_isChartForm V hPk hτ0 hτwP
  have hRbO : Rb₀ ∈ Ob := (hM.1.2.2 P τP R₁ Rb₀ hCorr ⟨hO.1 hR₁, wP, hPw, hc₁⟩
      ⟨(T.chRb D0 hD0).2.1 hRb₀, wbP, hτwP, hcb₀⟩).1 hR₁
  obtain ⟨D, hD, hCD, hsub, hsubb⟩ := hCoh.2 D0 hD0 P τP hc0 O' Ob R₁ Rb₀ hO hOb
    ⟨hO.1 hR₁, wP, hPw, hc₁⟩ ⟨(T.chRb D0 hD0).2.1 hRb₀, wbP, hτwP, hcb₀⟩ hR₁ hRbO
  obtain ⟨j, τ, hj, hτ, -⟩ := id hCD
  obtain ⟨R₀, hR₀, hc₀⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryHomeomorphismCoherent.exists_isCentredAt_of_isChartLift V hPΛ hj hPw
  have e0 : R₀ = R₁ := hPΛ.cen_uniq T.F.var ((T.chR D hD).2.1 hR₀) (hO.1 hR₁) hc₀ hc₁
  rw [e0] at hR₀
  have hOv : IsNormalVariety O' := hVΛ.openVar K O' T.F.X T.F.var hO ⟨R₁, hR₁⟩
  obtain ⟨S, hSf, hSD, hS0, hJS⟩ := hM'.2.1 D.R (T.chR D hD).1 hsub
  lift S to Finset K using hSf
  have hSne : S.Nonempty := by obtain ⟨f, hf, -⟩ := hS0; exact ⟨f, hf⟩
  have hpiP := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_uniformizer_of_isChartLift V D P j hj
  have hπR₁ : ((D.πR : D.R) : K) ∈ R₁ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_of_mem_spec hR₀ (D.πR).2
  have hπ0 : ((D.πR : D.R) : K) ≠ 0 := by
    intro h0
    have := hpiP.2.1
    rw [← hpiP.1, ← hPw.2, h0, BoundaryTubeSeminorm.localSeminorm_apply_zero] at this
    exact lt_irrefl _ this
  have hπnu : ¬ IsUnitIn R₁ ((D.πR : D.R) : K) := by
    refine (hc₁.2 _ hπR₁).2.1 ?_
    rw [hPw.2, hpiP.1]; exact hpiP.2.2
  ext r
  constructor
  · rintro ⟨Q, w, hQD, hQw, rfl⟩
    obtain ⟨R₂, hR₂, hsg, -, hmono⟩ := id hQD
    have hPc₂ : wP.IsCentredAt R₂ := BoundaryTubeSeminorm.isCenteredAt_of_liesOver_of_isCenter V hPw hsg.1
    have hQc₂ : w.IsCentredAt R₂ := BoundaryTubeSeminorm.isCenteredAt_of_liesOver_of_isCenter V hQw hsg.2.1
    obtain ⟨R₃, hR₃, hdom₃⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.exists_dominates_of_mem_normalizedBlowup hR₂
    have e3 : R₃ = R₁ := hPΛ.cen_uniq T.F.var (hO.1 hR₃) (hO.1 hR₁) (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts.isCentredAt_of_dominates hPc₂ hdom₃) hc₁
    rw [e3] at hdom₃
    have hπR₂ : ((D.πR : D.R) : K) ∈ R₂ := hdom₃.1 hπR₁
    have hmπ := BoundaryTubeSeminorm.mem_boundaryMonoid_of_pullback_eq_spanIn hPΛ T.F.var T.F.π hPc₂ (hO.1 hR₁) hc₁ hdom₃.1 hπR₁ hπ0 ((T.chR D hD).2.2 R₁ hR₀)
    obtain ⟨c, -, -, hsimQ⟩ := hmono _ hmπ (hsg.1.1 hπR₂) (hsg.2.1.1 hπR₂)
    have hpos : 0 < Q.seminorm ((D.πR : D.R) : K) := BoundaryTubeSeminorm.seminorm_pos_of_near_teichmuller V (hsg.2.1.1 hπR₂) hsimQ
    have hlt : Q.seminorm ((D.πR : D.R) : K) < 1 :=
      (hsg.2.1.2 _ hπR₂).2.2 (hdom₃.2 ⟨hπR₁, hπnu⟩).2
    have hsubQ : ∀ x : D.R, (x : K) ∈ Q.R :=
      fun x => hsg.2.1.1 (hdom₃.1 (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_of_mem_spec hR₀ x.2))
    have hleQ : ∀ x : D.R, Q.seminorm (x : K) ≤ 1 :=
      fun x => (hsg.2.1.2 _ (hdom₃.1 (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_of_mem_spec hR₀ x.2))).1
    obtain ⟨jQ, hjQ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsChartLiftOfUntiltPoint_of_frobeniusLiftBase V Λ K κ Kb hB hAC T.red D Q (T.compat D hD) hsubQ hleQ hpos hlt
    obtain ⟨τQ, τq, hτQ, hcorrQ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_isChartForm_corresponds_of_isChartLift V hAC hEveryPointCorrespondsToTilt hTPt D Q jQ hjQ
    obtain ⟨wbQ, hτQw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_liesOver_of_seminorm_le_one V τQ
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_algebraMap_le_one_of_isChartForm V D τQ τq hτQ)
    obtain ⟨Q', w', hjQ', hQ'w, hw'⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_mem_boundaryTube_of_isChartLift V T hBΛ hVΛ hIΛ hPΛ hD hjQ
    have hball := (hBall hAC hF1 K Kb jj T O' Ob J Jb hCoh hM hPo P τP R hCorr hR h1 hsnc D hD hCD hsub hsubb
      Q τQ ⟨jQ, τq, hjQ, hτQ, hcorrQ⟩).1 hQD
    refine ⟨τQ, wbQ, hball, hτQw, ?_⟩
    have hH1 := hM'.2.2.2.2.2 Q' τQ w' wbQ ⟨D, hD, jQ, τq, hjQ', hτQ, hcorrQ⟩ hQ'w hτQw (BoundaryTubeSeminorm.mem_boundaryTube_of_subset hsub hw')
    rw [← hH1]
    obtain ⟨R', hR', hc'⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryHomeomorphismCoherent.exists_isCentredAt_of_isChartLift V hPΛ hjQ' hQ'w
    have hwc₁ : w.IsCentredAt R₁ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts.isCentredAt_of_dominates hQc₂ hdom₃
    rw [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts.idealNorm_eq_iSup_of_span_eq hPΛ hOv (hsub hR₀) hwc₁ hSne
        (fun f hf => Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_of_mem_spec hR₀ (hSD hf)) (hJS R₁ hR₀),
      Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts.idealNorm_eq_iSup_of_span_eq hPΛ hOv (hsub hR') hc' hSne
        (fun f hf => Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_of_mem_spec hR' (hSD hf)) (hJS R' hR')]
    refine Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_congr _ _ _ (fun f hf => ?_)
    obtain ⟨s', hs'⟩ := Ideal.Quotient.mk_surjective (D.ι ⟨f, hSD hf⟩)
    rw [hQw.2, hQ'w.2]
    exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_affineRing_eq_untiltNorm_of_isChartLift V D Q jQ hjQ ⟨f, hSD hf⟩ s' hs').trans
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_affineRing_eq_untiltNorm_of_isChartLift V D Q' jQ hjQ' ⟨f, hSD hf⟩ s' hs').symm
  · rintro ⟨τ', wb, hTiltDist, hτ'w, rfl⟩
    obtain ⟨Rb₃, hRb₃, ⟨w1, hτP1, hc1⟩, ⟨w2, hτ'2, hc2⟩, -, hmonob⟩ := id hTiltDist
    obtain ⟨Rb₂, hRb₂, hc1₂⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryHomeomorphismCoherent.exists_isCentredAt_of_isChartForm V hPk hτ hτP1
    obtain ⟨Rb₄, hRb₄, hdomb⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.exists_dominates_of_mem_normalizedBlowup hRb₃
    have e4 : Rb₄ = Rb₂ := hPk.cen_uniq T.Fb.var (hOb.1 hRb₄) ((T.chRb D hD).2.1 hRb₂)
      (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts.isCentredAt_of_dominates hc1 hdomb) hc1₂
    rw [e4] at hdomb
    have hπRb₂ : ((D.πRb : D.Rb) : Kb) ∈ Rb₂ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_of_mem_spec hRb₂ (D.πRb).2
    have hπRb₃ : ((D.πRb : D.Rb) : Kb) ∈ Rb₃ := hdomb.1 hπRb₂
    have htp : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTiltPoint V D.C τ := hτ.2.1
    have hpiT := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_tiltUniformizer_of_isChartForm V D τP τ hτ
    have hposP : 0 < τP.seminorm ((D.πRb : D.Rb) : Kb) := by
      rw [hpiT]; exact_mod_cast (pos_iff_ne_zero.2 (fun h0 => htp.1 (V.eq_zero _ h0)))
    have hltP : τP.seminorm ((D.πRb : D.Rb) : Kb) < 1 := by rw [hpiT]; exact_mod_cast htp.2
    have hπb0 : ((D.πRb : D.Rb) : Kb) ≠ 0 := by
      intro h0
      rw [← hτP1.2, h0, BoundaryTubeSeminorm.localSeminorm_apply_zero] at hposP
      exact lt_irrefl _ hposP
    have hπbnu : ¬ IsUnitIn Rb₂ ((D.πRb : D.Rb) : Kb) := by
      refine (hc1₂.2 _ hπRb₂).2.1 ?_
      rw [hτP1.2]; exact hltP
    have hmπ := BoundaryTubeSeminorm.mem_boundaryMonoid_of_pullback_eq_spanIn hPk T.Fb.var T.Fb.π hc1 ((T.chRb D hD).2.1 hRb₂) hc1₂ hdomb.1 hπRb₂ hπb0
      ((T.chRb D hD).2.2 Rb₂ hRb₂)
    have hmemP : ((D.πRb : D.Rb) : Kb) ∈ τP.R := by rw [← hτP1.1]; exact hc1.1 hπRb₃
    have hmem' : ((D.πRb : D.Rb) : Kb) ∈ τ'.R := by rw [← hτ'2.1]; exact hc2.1 hπRb₃
    have hpos : 0 < τ'.seminorm ((D.πRb : D.Rb) : Kb) := BoundaryTubeSeminorm.seminorm_pos_of_fractionNorm_sub_lt V hmemP hmem' (hmonob _ hmπ hmemP hmem')
    have hlt : τ'.seminorm ((D.πRb : D.Rb) : Kb) < 1 := by
      rw [← hτ'2.2]; exact (hc2.2 _ hπRb₃).2.2 (hdomb.2 ⟨hπRb₂, hπbnu⟩).2
    have hsub' : ∀ x : D.Rb, (x : Kb) ∈ τ'.R := fun x => by
      rw [← hτ'2.1]; exact hc2.1 (hdomb.1 (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_of_mem_spec hRb₂ x.2))
    have hle' : ∀ x : D.Rb, τ'.seminorm (x : Kb) ≤ 1 := fun x => by
      rw [← hτ'2.2]; exact (hc2.2 _ (hdomb.1 (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_of_mem_spec hRb₂ x.2))).1
    obtain ⟨τq', hτq'⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsChartFormOfTiltPoint V Λ K κ Kb T.red D τ' (T.compat D hD) hsub' hle' hpos hlt
    obtain ⟨Q, jQ, hjQ, hcorrQ, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_isChartLift_corresponds_of_isChartForm V hAC hB hTL hTeichmullerLiftIsChartLift hCB (hUL K Kb) D τ' τq' hτq'
    obtain ⟨Q', w', hjQ', hQ'w, hw'⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_mem_boundaryTube_of_isChartLift V T hBΛ hVΛ hIΛ hPΛ hD hjQ
    have hball := (hBall hAC hF1 K Kb jj T O' Ob J Jb hCoh hM hPo P τP R hCorr hR h1 hsnc D hD hCD hsub hsubb
      Q' τ' ⟨jQ, τq', hjQ', hτq', hcorrQ⟩).2 hTiltDist
    exact ⟨Q', w', hball, hQ'w,
      (hM'.2.2.2.2.2 Q' τ' w' wb ⟨D, hD, jQ, τq', hjQ', hτq', hcorrQ⟩ hQ'w hτ'w (BoundaryTubeSeminorm.mem_boundaryTube_of_subset hsub hw')).symm⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
