import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.CenteredPointCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.MaxNormOfGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.PrincipalBoundaryCenterComparison
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.CenteredSeminormOnNormalizedBlowup
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryHomeomorphismCoherent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable (V : PerfectCompleteValuation p O) {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
  {K Kb : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
  {m : ℕ} {t : Fin m → Λ} {jj : ℕ} (T : TiltPairWithChartBasis V Λ K kb Kb t jj)

theorem isCenterOfUntiltPointIn_restrict_chart (hVΛ : VarietyProperties Λ) (hNΛ : NormalizedBlowupProperties Λ) (hPΛ : ValuativePointProperties Λ) {O' : PointSpace Λ K} {J : IdealSheaf Λ K}
    (hO : IsOpenSubspace O' T.F.X) (hJi : IsCoherentIdeal O' J) {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb} (hD : D ∈ T.ch)
    (hsub : spec D.R ⊆ O') {S : Set K} (hJS : ∀ R ∈ spec D.R, J R = spanIn R S) {P : UntiltPoint V Λ K t}
    {j : D.S →+* WittVector p O} (hj : D.IsChartLift V P j) {R : Subalgebra Λ K} (hR : IsCenterOfUntiltPointIn (normalizedBlowup O' J) P R) :
    IsCenterOfUntiltPointIn (normalizedBlowup (spec D.R) (fun R' => spanIn R' S)) P R := by
  obtain ⟨hRn, w, hPw, hwc⟩ := hR
  obtain ⟨hjR, -⟩ := id hj
  refine ⟨Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts.mem_normalizedBlowup_spec_of_isCentredAt hVΛ hNΛ hPΛ T.F.var hO hJi (T.chR D hD).1 hsub hJS hRn hwc ?_ ?_, w, hPw, hwc⟩
  · intro x hx; rw [hPw.1]; exact hjR ⟨x, hx⟩
  · intro f hf; rw [hPw.2]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_affineRing_le_one_of_isChartLift V D P j hj ⟨f, hf⟩

theorem isCenterOfTiltPointIn_restrict_chart (hVk : VarietyProperties kb) (hNk : NormalizedBlowupProperties kb) (hPk : ValuativePointProperties kb) {Ob : PointSpace kb Kb} {Jb : IdealSheaf kb Kb}
    (hOb : IsOpenSubspace Ob T.Fb.X) (hJbi : IsCoherentIdeal Ob Jb) {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb} (hD : D ∈ T.ch)
    (hsubb : spec D.Rb ⊆ Ob) {Sb : Set Kb} (hJSb : ∀ R ∈ spec D.Rb, Jb R = spanIn R Sb) {τP : TiltPoint V kb Kb}
    {τ : D.S →+* O} (hτ : D.IsChartForm V τP τ) {Rb : Subalgebra kb Kb} (hRb : IsCenterOfTiltPointIn (normalizedBlowup Ob Jb) τP Rb) :
    IsCenterOfTiltPointIn (normalizedBlowup (spec D.Rb) (fun R' => spanIn R' Sb)) τP Rb := by
  obtain ⟨hRbn, wb, hτw, hwbc⟩ := hRb
  obtain ⟨hτR, -⟩ := id hτ
  refine ⟨Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts.mem_normalizedBlowup_spec_of_isCentredAt hVk hNk hPk T.Fb.var hOb hJbi (T.chRb D hD).1 hsubb hJSb hRbn hwbc ?_ ?_,
    wb, hτw, hwbc⟩
  · intro x hx; rw [hτw.1]; exact hτR ⟨x, hx⟩
  · intro f hf
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ιb ⟨f, hf⟩)
    rw [hτw.2]
    exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_tiltAffineRing_eq_of_isChartForm V D τP τ hτ ⟨f, hf⟩ s hs).le.trans (by exact_mod_cast V.le_one _)

theorem center_le_iff_tiltCenter_le_of_corresponds {red₀ : Λ →+* kb} {e : ℕ} {s₀ : Fin e → Λ} {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s₀ t φ)
    (hTC : CenterLeIffTiltCenterLeOfPrincipalBoundary V Λ kb hB) (hCoh : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.IsCoherentTiltPair T) (hAC : MonicPolynomialsHaveRoots V)
    (hBΛ : ChartAxioms Λ) (hVΛ : VarietyProperties Λ) (hIΛ : IdealSheafProperties Λ) (hPΛ : ValuativePointProperties Λ) (hNΛ : NormalizedBlowupProperties Λ)
    (hBk : ChartAxioms kb) (hVk : VarietyProperties kb) (hIk : IdealSheafProperties kb) (hPk : ValuativePointProperties kb) (hNk : NormalizedBlowupProperties kb)
    {O' : PointSpace Λ K} {Ob : PointSpace kb Kb} {J : IdealSheaf Λ K} {Jb : IdealSheaf kb Kb}
    (hM : T.IsMatchedIdealPair O' Ob J Jb) (hPo : T.IsConstantOnPolydiscs O' Ob J Jb)
    {P₁ P₂ : UntiltPoint V Λ K t} {τ₁ τ₂ : TiltPoint V kb Kb} {R₁ R₂ : Subalgebra Λ K} {Rb₁ Rb₂ : Subalgebra kb Kb}
    (hc₁ : T.Corresponds P₁ τ₁) (hc₂ : T.Corresponds P₂ τ₂)
    (hR₁ : IsCenterOfUntiltPointIn (normalizedBlowup O' J) P₁ R₁) (hR₂ : IsCenterOfUntiltPointIn (normalizedBlowup O' J) P₂ R₂)
    (hRb₁ : IsCenterOfTiltPointIn (normalizedBlowup Ob Jb) τ₁ Rb₁) (hRb₂ : IsCenterOfTiltPointIn (normalizedBlowup Ob Jb) τ₂ Rb₂) :
    (R₁ ≤ R₂ ↔ Rb₁ ≤ Rb₂) := by
  have hO : IsOpenSubspace O' T.F.X := hM.1.1
  have hOb : IsOpenSubspace Ob T.Fb.X := hM.1.2.1
  have hJi : IsCoherentIdeal O' J := hM.2.1
  have hJbi : IsCoherentIdeal Ob Jb := hM.2.2.2.1
  obtain ⟨hR₁n, w₁, hP₁w, hw₁c⟩ := id hR₁
  obtain ⟨hR₂n, w₂, hP₂w, hw₂c⟩ := id hR₂
  obtain ⟨hRb₁n, wb₁, hτ₁w, hwb₁c⟩ := id hRb₁
  obtain ⟨hRb₂n, wb₂, hτ₂w, hwb₂c⟩ := id hRb₂
  obtain ⟨R₀₁, hR₀₁, hd₁⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.exists_dominates_of_mem_normalizedBlowup hR₁n
  obtain ⟨R₀₂, hR₀₂, hd₂⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.exists_dominates_of_mem_normalizedBlowup hR₂n
  obtain ⟨Rb₀₁, hRb₀₁, hdb₁⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.exists_dominates_of_mem_normalizedBlowup hRb₁n
  obtain ⟨Rb₀₂, hRb₀₂, hdb₂⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.exists_dominates_of_mem_normalizedBlowup hRb₂n
  have c₁ : w₁.IsCentredAt R₀₁ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts.isCentredAt_of_dominates hw₁c hd₁
  have c₂ : w₂.IsCentredAt R₀₂ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts.isCentredAt_of_dominates hw₂c hd₂
  have cb₁ : wb₁.IsCentredAt Rb₀₁ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts.isCentredAt_of_dominates hwb₁c hdb₁
  have cb₂ : wb₂.IsCentredAt Rb₀₂ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts.isCentredAt_of_dominates hwb₂c hdb₂
  obtain ⟨D0, hD0, hC0⟩ := hc₁
  obtain ⟨D2, hD2, hC2⟩ := hc₂
  obtain ⟨D, hD, hC₁, hsub, hsubb⟩ := hCoh.2 D0 hD0 P₁ τ₁ hC0 O' Ob R₀₁ Rb₀₁ hO hOb
    ⟨hO.1 hR₀₁, w₁, hP₁w, c₁⟩ ⟨hOb.1 hRb₀₁, wb₁, hτ₁w, cb₁⟩ hR₀₁ hRb₀₁
  obtain ⟨j₁, τ₁', hj₁, hτ₁, -⟩ := id hC₁
  have hR₀₁D : R₀₁ ∈ spec D.R := by
    obtain ⟨R', hR', c'⟩ := exists_isCentredAt_of_isChartLift V hPΛ hj₁ hP₁w
    rw [hPΛ.cen_uniq T.F.var ((T.chR D hD).2.1 hR') (hO.1 hR₀₁) c' c₁] at hR'; exact hR'
  have hRb₀₁D : Rb₀₁ ∈ spec D.Rb := by
    obtain ⟨R', hR', c'⟩ := exists_isCentredAt_of_isChartForm V hPk hτ₁ hτ₁w
    rw [hPk.cen_uniq T.Fb.var ((T.chRb D hD).2.1 hR') (hOb.1 hRb₀₁) c' cb₁] at hR'; exact hR'
  obtain ⟨S, hSf, hSD, hS0, hJS⟩ := hJi D.R (T.chR D hD).1 hsub
  obtain ⟨Sb, hSbf, hSbD, hSb0, hJSb⟩ := hJbi D.Rb (T.chRb D hD).1 hsubb
  lift S to Finset K using hSf
  lift Sb to Finset Kb using hSbf
  have hMP : D.IsMatchedWithPolyCondition V t S Sb :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.MaxNormIdealNorm.isMatchedWithPolyCondition_of_generators V T hBΛ hVΛ hIΛ hPΛ hBk hVk hIk hPk hM hPo hD hsub hsubb
      (fun f hf => hSD hf) (fun f hf => hSbD hf) hS0 hSb0 hJS hJSb
  have key : D.Corresponds V P₂ τ₂ → (R₁ ≤ R₂ ↔ Rb₁ ≤ Rb₂) := by
    intro hC₂
    obtain ⟨j₂, τ₂', hj₂, hτ₂, -⟩ := id hC₂
    exact hTC hAC K Kb jj T.F T.Fb T.red D S Sb (T.chR D hD).1 (T.chR D hD).2.1 (T.chRb D hD).1
      (T.chRb D hD).2.1 T.red_onto (T.compat D hD) (T.chR D hD).2.2 (T.chRb D hD).2.2 hMP P₂ P₁ τ₂ τ₁ R₂ R₁ Rb₂ Rb₁
      hC₂ hC₁ (isCenterOfUntiltPointIn_restrict_chart V T hVΛ hNΛ hPΛ hO hJi hD hsub hJS hj₂ hR₂)
      (isCenterOfUntiltPointIn_restrict_chart V T hVΛ hNΛ hPΛ hO hJi hD hsub hJS hj₁ hR₁)
      (isCenterOfTiltPointIn_restrict_chart V T hVk hNk hPk hOb hJbi hD hsubb hJSb hτ₂ hRb₂)
      (isCenterOfTiltPointIn_restrict_chart V T hVk hNk hPk hOb hJbi hD hsubb hJSb hτ₁ hRb₁)
  constructor
  · intro hle
    have h0 : R₀₁ ≤ R₀₂ :=
      Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.le_of_dominates_of_le hBΛ hVΛ T.F.var hle (hPΛ.cen_loc hw₂c) (hO.1 hR₀₁) (hO.1 hR₀₂) hd₁ hd₂
    have hR₀₂D : R₀₂ ∈ spec D.R :=
      hVΛ.chart_mem T.F.var (T.chR D hD).2.1 (hO.1 hR₀₂) ((Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_of_mem_spec hR₀₁D).trans h0)
    exact (key (corresponds_of_isCentredAt_untilt V T hB hCoh hAC hPΛ hD hD2 hC2 hP₂w hR₀₂D c₂)).1 hle
  · intro hle
    have h0 : Rb₀₁ ≤ Rb₀₂ :=
      Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.le_of_dominates_of_le hBk hVk T.Fb.var hle (hPk.cen_loc hwb₂c) (hOb.1 hRb₀₁) (hOb.1 hRb₀₂) hdb₁ hdb₂
    have hRb₀₂D : Rb₀₂ ∈ spec D.Rb :=
      hVk.chart_mem T.Fb.var (T.chRb D hD).2.1 (hOb.1 hRb₀₂) ((Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_of_mem_spec hRb₀₁D).trans h0)
    exact (key (corresponds_of_isCentredAt_tilt V T hCoh hPk hD hD2 hC2 hτ₂w hRb₀₂D cb₂)).2 hle

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryHomeomorphismCoherent
