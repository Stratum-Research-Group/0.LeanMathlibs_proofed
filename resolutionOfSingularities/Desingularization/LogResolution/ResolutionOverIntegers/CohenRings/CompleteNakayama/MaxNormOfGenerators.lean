import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.BoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.CenterComparisonOnChart
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.PointsRealizingIdealNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.MaxNormIdealNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable (V : PerfectCompleteValuation p O) {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
  {K Kb : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
  {m : ℕ} {t : Fin m → Λ} {jj : ℕ} (T : TiltPairWithChartBasis V Λ K kb Kb t jj)

theorem exists_untiltMaxNorm_eq_idealNorm (hB : ChartAxioms Λ) (hVa : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hP : ValuativePointProperties Λ) {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb}
    (hD : D ∈ T.ch) {O' : PointSpace Λ K} {J : IdealSheaf Λ K} (hO : IsOpenSubspace O' T.F.X) (hsub : spec D.R ⊆ O')
    {S : Finset K} (hSne : S.Nonempty) (hSD : ∀ f ∈ S, f ∈ D.R) (hJS : ∀ R ∈ spec D.R, J R = spanIn R (S : Set K))
    {P : UntiltPoint V Λ K t} {j : D.S →+* WittVector p O} (h : D.IsChartLift V P j) :
    ∃ (P' : UntiltPoint V Λ K t) (w : LocalSeminorm Λ K), D.IsChartLift V P' j ∧ P'.LiesOver w ∧ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.F O' ∧
      untiltMaxNorm P S = idealNorm O' J w := by
  obtain ⟨P', w, h', hov, hw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_mem_boundaryTube_of_isChartLift V T hB hVa hI hP hD h
  obtain ⟨hwX, hπ, R', ⟨hR', hb⟩, hc⟩ := hw
  have hOv : IsNormalVariety O' := hVa.openVar K O' T.F.X T.F.var hO ⟨R', hsub hR'⟩
  refine ⟨P', w, h', hov, ⟨hwX, hπ, R', ⟨hsub hR', hb⟩, hc⟩, ?_⟩
  rw [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts.idealNorm_eq_iSup_of_span_eq hP hOv (hsub hR') hc hSne
    (fun f hf => Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_of_mem_spec hR' (hSD f hf)) (hJS R' hR')]
  unfold untiltMaxNorm
  refine Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_congr _ _ _ (fun f hf => ?_)
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ι ⟨f, hSD f hf⟩)
  rw [hov.2]
  exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_affineRing_eq_untiltNorm_of_isChartLift V D P j h ⟨f, hSD f hf⟩ s hs).trans
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_affineRing_eq_untiltNorm_of_isChartLift V D P' j h' ⟨f, hSD f hf⟩ s hs).symm

theorem exists_tiltMaxNorm_eq_idealNorm (hB : ChartAxioms kb) (hVa : VarietyProperties kb) (hI : IdealSheafProperties kb) (hP : ValuativePointProperties kb) {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb}
    (hD : D ∈ T.ch) {Ob : PointSpace kb Kb} {Jb : IdealSheaf kb Kb} (hO : IsOpenSubspace Ob T.Fb.X) (hsub : spec D.Rb ⊆ Ob)
    {S : Finset Kb} (hSne : S.Nonempty) (hSD : ∀ f ∈ S, f ∈ D.Rb)
    (hJS : ∀ R ∈ spec D.Rb, Jb R = spanIn R (S : Set Kb))
    {τP : TiltPoint V kb Kb} {τ : D.S →+* O} (h : D.IsChartForm V τP τ) :
    ∃ (τP' : TiltPoint V kb Kb) (w : LocalSeminorm kb Kb), D.IsChartForm V τP' τ ∧ τP'.LiesOver w ∧ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.Fb Ob ∧
      tiltMaxNorm τP S = idealNorm Ob Jb w := by
  obtain ⟨τP', w, h', hov, hw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_mem_boundaryTube_of_isChartForm V T hB hVa hI hP hD h
  obtain ⟨hwX, hπ, R', ⟨hR', hb⟩, hc⟩ := hw
  have hOv : IsNormalVariety Ob := hVa.openVar Kb Ob T.Fb.X T.Fb.var hO ⟨R', hsub hR'⟩
  refine ⟨τP', w, h', hov, ⟨hwX, hπ, R', ⟨hsub hR', hb⟩, hc⟩, ?_⟩
  rw [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts.idealNorm_eq_iSup_of_span_eq hP hOv (hsub hR') hc hSne
    (fun f hf => Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_of_mem_spec hR' (hSD f hf)) (hJS R' hR')]
  unfold tiltMaxNorm
  refine Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_congr _ _ _ (fun f hf => ?_)
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ιb ⟨f, hSD f hf⟩)
  rw [hov.2]
  exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_tiltAffineRing_eq_of_isChartForm V D τP τ h ⟨f, hSD f hf⟩ s hs).trans
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_tiltAffineRing_eq_of_isChartForm V D τP' τ h' ⟨f, hSD f hf⟩ s hs).symm

theorem isMatchedWithPolyCondition_of_generators (hBΛ : ChartAxioms Λ) (hVΛ : VarietyProperties Λ) (hIΛ : IdealSheafProperties Λ) (hPΛ : ValuativePointProperties Λ) (hBk : ChartAxioms kb) (hVk : VarietyProperties kb)
    (hIk : IdealSheafProperties kb) (hPk : ValuativePointProperties kb) {O' : PointSpace Λ K} {Ob : PointSpace kb Kb} {J : IdealSheaf Λ K} {Jb : IdealSheaf kb Kb}
    (hM : T.IsMatchedIdealPair O' Ob J Jb) (hPo : T.IsConstantOnPolydiscs O' Ob J Jb) {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb} (hD : D ∈ T.ch)
    (hsub : spec D.R ⊆ O') (hsubb : spec D.Rb ⊆ Ob) {S : Finset K} {Sb : Finset Kb}
    (hSD : ∀ f ∈ S, f ∈ D.R) (hSbD : ∀ f ∈ Sb, f ∈ D.Rb) (hS0 : ∃ f ∈ S, f ≠ 0) (hSb0 : ∃ f ∈ Sb, f ≠ 0)
    (hJS : ∀ R ∈ spec D.R, J R = spanIn R (S : Set K)) (hJSb : ∀ R ∈ spec D.Rb, Jb R = spanIn R (Sb : Set Kb)) :
    D.IsMatchedWithPolyCondition V t S Sb := by
  have hO : IsOpenSubspace O' T.F.X := hM.1.1
  have hOb : IsOpenSubspace Ob T.Fb.X := hM.1.2.1
  have hSne : S.Nonempty := by
    obtain ⟨f, hf, -⟩ := hS0
    exact ⟨f, hf⟩
  have hSbne : Sb.Nonempty := by
    obtain ⟨f, hf, -⟩ := hSb0
    exact ⟨f, hf⟩
  have hcos : ∀ R ∈ spec D.R, spanIn R {((D.πR : D.R) : K)} ⊆ radicalIn R (spanIn R (S : Set K)) := fun R hR => by
    have := hM.2.2.1 R (hsub hR)
    rwa [(T.chR D hD).2.2 R hR, hJS R hR] at this
  have hcosb : ∀ R ∈ spec D.Rb, spanIn R {((D.πRb : D.Rb) : Kb)} ⊆ radicalIn R (spanIn R (Sb : Set Kb)) :=
    fun R hR => by
      have := hM.2.2.2.2.1 R (hsubb hR)
      rwa [(T.chRb D hD).2.2 R hR, hJSb R hR] at this
  obtain ⟨r₀, γ, I, h1, h2, h3, hU, hT⟩ := hPo D hD
  refine ⟨hSD, hSbD, hS0, hSb0, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts.exists_pow_eq_sum_mul_of_le_radicalIn hVΛ hIΛ (T.chR D hD).1 hSD hS0 (D.πR).2 hcos,
    Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts.exists_pow_eq_sum_mul_of_le_radicalIn hVk hIk (T.chRb D hD).1 hSbD hSb0 (D.πRb).2 hcosb, ?_, r₀, γ, I, h1, h2, h3, ?_, ?_⟩
  · rintro P τP ⟨j, τ, hj, hτ, hc⟩
    obtain ⟨P', w, hj', hov, hw, e1⟩ := exists_untiltMaxNorm_eq_idealNorm V T hBΛ hVΛ hIΛ hPΛ hD hO hsub hSne hSD hJS hj
    obtain ⟨τP', wb, hτ', hovb, -, e2⟩ := exists_tiltMaxNorm_eq_idealNorm V T hBk hVk hIk hPk hD hOb hsubb hSbne hSbD hJSb hτ
    rw [e1, e2]
    exact hM.2.2.2.2.2 P' τP' w wb ⟨D, hD, j, τ, hj', hτ', hc⟩ hov hovb hw
  · intro P Q j j' hj hj' hin
    obtain ⟨P', w, hjP, hovP, hwP, eP⟩ := exists_untiltMaxNorm_eq_idealNorm V T hBΛ hVΛ hIΛ hPΛ hD hO hsub hSne hSD hJS hj
    obtain ⟨Q', w', hjQ, hovQ, -, eQ⟩ := exists_untiltMaxNorm_eq_idealNorm V T hBΛ hVΛ hIΛ hPΛ hD hO hsub hSne hSD hJS hj'
    rw [eP, eQ]
    exact hU P' Q' j j' w w' hjP hjQ hovP hovQ hwP hin
  · intro τP τQ τ τ' hτ hτ' hin
    obtain ⟨τP', w, hτP, hovP, hwP, eP⟩ := exists_tiltMaxNorm_eq_idealNorm V T hBk hVk hIk hPk hD hOb hsubb hSbne hSbD hJSb hτ
    obtain ⟨τQ', w', hτQ, hovQ, -, eQ⟩ := exists_tiltMaxNorm_eq_idealNorm V T hBk hVk hIk hPk hD hOb hsubb hSbne hSbD hJSb hτ'
    rw [eP, eQ]
    exact hT τP' τQ' τ τ' w w' hτP hτQ hovP hovQ hwP hin

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.MaxNormIdealNorm
