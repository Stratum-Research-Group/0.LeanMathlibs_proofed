import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.TiltingSncComparison
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.MaxNormOfGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.CenteredPointCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.CenterComparisonOnCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.CenteredSeminormOnNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.CosupportedIdealNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem sncAtCenterIffTiltSnc_of_onChart (V : PerfectCompleteValuation p O) (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p]
    {red₀ : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : FrobeniusLiftBase Λ p κ red₀ s t φ)
    (hTR : SncIffTiltSncOnChartOfBoundedSeminorms V Λ κ hB)
    (hBΛ : ChartAxioms Λ) (hVΛ : VarietyProperties Λ) (hIΛ : IdealSheafProperties Λ) (hPΛ : ValuativePointProperties Λ) (hNΛ : NormalizedBlowupProperties Λ)
    (hBk : ChartAxioms κ) (hVk : VarietyProperties κ) (hIk : IdealSheafProperties κ) (hPk : ValuativePointProperties κ) (hNk : NormalizedBlowupProperties κ) : SncAtCenterIffTiltSnc V Λ κ hB := by
  intro hAC hF1 K Kb _ _ _ _ _ _ jj T O' Ob J Jb hCoh hM hPo P τP R Rb hCorr hR hRb _h1
  have hO : IsOpenSubspace O' T.F.X := hM.1.1
  have hOb : IsOpenSubspace Ob T.Fb.X := hM.1.2.1
  have hJi : IsCoherentIdeal O' J := hM.2.1
  have hJbi : IsCoherentIdeal Ob Jb := hM.2.2.2.1
  obtain ⟨hRn, w, hPw, hwc⟩ := id hR
  obtain ⟨hRbn, wb, hτw, hwbc⟩ := id hRb
  obtain ⟨R₁, hR₁, hdom⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.exists_dominates_of_mem_normalizedBlowup hRn
  obtain ⟨Rb₁, hRb₁, hdomb⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.exists_dominates_of_mem_normalizedBlowup hRbn
  obtain ⟨D0, hD0, hc0⟩ := hCorr
  obtain ⟨D, hD, hCD, hsub, hsubb⟩ := hCoh.2 D0 hD0 P τP hc0 O' Ob R₁ Rb₁ hO hOb
    ⟨hO.1 hR₁, w, hPw, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts.isCentredAt_of_dominates hwc hdom⟩ ⟨hOb.1 hRb₁, wb, hτw, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts.isCentredAt_of_dominates hwbc hdomb⟩
    hR₁ hRb₁
  obtain ⟨S, hSf, hSD, hS0, hJS⟩ := hJi D.R (T.chR D hD).1 hsub
  obtain ⟨Sb, hSbf, hSbD, hSb0, hJSb⟩ := hJbi D.Rb (T.chRb D hD).1 hsubb
  lift S to Finset K using hSf
  lift Sb to Finset Kb using hSbf
  obtain ⟨j, τ, hj, hτ, -⟩ := id hCD
  have hMP : D.IsMatchedWithPolyCondition V t S Sb :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.MaxNormIdealNorm.isMatchedWithPolyCondition_of_generators V T hBΛ hVΛ hIΛ hPΛ hBk hVk hIk hPk hM hPo hD hsub hsubb
      (fun f hf => hSD hf) (fun f hf => hSbD hf) hS0 hSb0 hJS hJSb
  exact hTR hF1 hAC K Kb jj T.F T.Fb T.red D S Sb (T.chR D hD).1 (T.chR D hD).2.1 (T.chRb D hD).1
    (T.chRb D hD).2.1 T.red_onto (T.compat D hD) (T.chR D hD).2.2 (T.chRb D hD).2.2
    (fun R' hR' => T.snc R' ((T.chR D hD).2.1 hR')) (fun R' hR' => T.sncb R' ((T.chRb D hD).2.1 hR')) hMP P τP R Rb
    hCD (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryHomeomorphismCoherent.isCenterOfUntiltPointIn_restrict_chart V T hVΛ hNΛ hPΛ hO hJi hD hsub hJS hj hR)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryHomeomorphismCoherent.isCenterOfTiltPointIn_restrict_chart V T hVk hNk hPk hOb hJbi hD hsubb hJSb hτ hRb)

theorem existsSncCoordsSameNorms_of_onChart (V : PerfectCompleteValuation p O) (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p]
    {red₀ : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : FrobeniusLiftBase Λ p κ red₀ s t φ)
    (hTR : ExistsSncCoordsSameNormsOnChart V Λ κ hB)
    (hBΛ : ChartAxioms Λ) (hVΛ : VarietyProperties Λ) (hIΛ : IdealSheafProperties Λ) (hPΛ : ValuativePointProperties Λ) (hNΛ : NormalizedBlowupProperties Λ)
    (hBk : ChartAxioms κ) (hVk : VarietyProperties κ) (hIk : IdealSheafProperties κ) (hPk : ValuativePointProperties κ) (hNk : NormalizedBlowupProperties κ) : ExistsSncCoordsSameNorms V Λ κ hB := by
  intro hAC hF1 K Kb _ _ _ _ _ _ jj T O' Ob J Jb hCoh hM hPo P τP R Rb hCorr hR hRb h1 hsnc
  have hO : IsOpenSubspace O' T.F.X := hM.1.1
  have hOb : IsOpenSubspace Ob T.Fb.X := hM.1.2.1
  have hJi : IsCoherentIdeal O' J := hM.2.1
  have hJbi : IsCoherentIdeal Ob Jb := hM.2.2.2.1
  obtain ⟨hRn, w, hPw, hwc⟩ := id hR
  obtain ⟨hRbn, wb, hτw, hwbc⟩ := id hRb
  obtain ⟨R₀, hR₀, hd⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.exists_dominates_of_mem_normalizedBlowup hRn
  obtain ⟨Rb₀, hRb₀, hdb⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.exists_dominates_of_mem_normalizedBlowup hRbn
  have c₀ : w.IsCentredAt R₀ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts.isCentredAt_of_dominates hwc hd
  have cb₀ : wb.IsCentredAt Rb₀ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts.isCentredAt_of_dominates hwbc hdb
  obtain ⟨D0, hD0, hC0⟩ := hCorr
  obtain ⟨D, hD, hC, hsub, hsubb⟩ := hCoh.2 D0 hD0 P τP hC0 O' Ob R₀ Rb₀ hO hOb
    ⟨hO.1 hR₀, w, hPw, c₀⟩ ⟨hOb.1 hRb₀, wb, hτw, cb₀⟩ hR₀ hRb₀
  obtain ⟨j, τ, hj, hτ, -⟩ := id hC
  have hR₀D : R₀ ∈ spec D.R := by
    obtain ⟨R', hR', c'⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryHomeomorphismCoherent.exists_isCentredAt_of_isChartLift V hPΛ hj hPw
    rw [hPΛ.cen_uniq T.F.var ((T.chR D hD).2.1 hR') (hO.1 hR₀) c' c₀] at hR'
    exact hR'
  obtain ⟨S, hSf, hSD, hS0, hJS⟩ := hJi D.R (T.chR D hD).1 hsub
  obtain ⟨Sb, hSbf, hSbD, hSb0, hJSb⟩ := hJbi D.Rb (T.chRb D hD).1 hsubb
  lift S to Finset K using hSf
  lift Sb to Finset Kb using hSbf
  have hMP : D.IsMatchedWithPolyCondition V t S Sb :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.MaxNormIdealNorm.isMatchedWithPolyCondition_of_generators V T hBΛ hVΛ hIΛ hPΛ hBk hVk hIk hPk hM hPo hD hsub hsubb
      (fun f hf => hSD hf) (fun f hf => hSbD hf) hS0 hSb0 hJS hJSb
  obtain ⟨C, Cb, h, hC1, hC2, hval⟩ := hTR hAC hF1 K Kb jj T.F T.Fb T.red D S Sb (T.chR D hD).1 (T.chR D hD).2.1
    (T.chRb D hD).1 (T.chRb D hD).2.1 T.red_onto (T.compat D hD) (T.chR D hD).2.2 (T.chRb D hD).2.2
    (fun R' hR' => T.snc R' ((T.chR D hD).2.1 hR')) (fun R' hR' => T.sncb R' ((T.chRb D hD).2.1 hR')) hMP P τP R Rb hC
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryHomeomorphismCoherent.isCenterOfUntiltPointIn_restrict_chart V T hVΛ hNΛ hPΛ hO hJi hD hsub hJS hj hR)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryHomeomorphismCoherent.isCenterOfTiltPointIn_restrict_chart V T hVk hNk hPk hOb hJbi hD hsubb hJSb hτ hRb) h1 hsnc
  refine ⟨C, Cb, h, hC1, hC2, ?_⟩
  intro P' τP' R' Rb' hc' hR' hRb' hle
  obtain ⟨hR'n, w', hP'w, hw'c⟩ := id hR'
  obtain ⟨R₀', hR₀', hd'⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.exists_dominates_of_mem_normalizedBlowup hR'n
  have c' : w'.IsCentredAt R₀' := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts.isCentredAt_of_dominates hw'c hd'
  have h0 : R₀ ≤ R₀' :=
    Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.le_of_dominates_of_le hBΛ hVΛ T.F.var hle (hPΛ.cen_loc hw'c) (hO.1 hR₀) (hO.1 hR₀') hd hd'
  have hR₀'D : R₀' ∈ spec D.R :=
    hVΛ.chart_mem T.F.var (T.chR D hD).2.1 (hO.1 hR₀') ((Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_of_mem_spec hR₀D).trans h0)
  obtain ⟨D2, hD2, hC2'⟩ := hc'
  have hCD : D.Corresponds V P' τP' :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryHomeomorphismCoherent.corresponds_of_isCentredAt_untilt V T hB hCoh hAC hPΛ hD hD2 hC2' hP'w hR₀'D c'
  obtain ⟨j', τ', hj', hτ', -⟩ := id hCD
  exact hval P' τP' R' Rb' hCD (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryHomeomorphismCoherent.isCenterOfUntiltPointIn_restrict_chart V T hVΛ hNΛ hPΛ hO hJi hD hsub hJS hj' hR')
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryHomeomorphismCoherent.isCenterOfTiltPointIn_restrict_chart V T hVk hNk hPk hOb hJbi hD hsubb hJSb hτ' hRb') hle

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
