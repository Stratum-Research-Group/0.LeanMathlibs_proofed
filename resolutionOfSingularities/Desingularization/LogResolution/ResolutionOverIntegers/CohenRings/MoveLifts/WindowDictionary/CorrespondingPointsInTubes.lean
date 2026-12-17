import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.PrincipalIffPowPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.CorrespondingPointsOverCenter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.CoherentTiltPair
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPointOfChartPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPointOfTubePoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TeichmullerLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealNormOfGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.PowersInRadical
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalVarieties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialPointIdealNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.PrincipalityTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem exists_corresponds_mem_tubes (V : PerfectCompleteValuation p O) (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p]
    {red₀ : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red₀ s t φ)
    (hTub : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryHomeomorphismCoherent V Λ κ hB)
    (hEveryPointCorrespondsToTilt : ∀ (n : ℕ) (S : Type u) [CommRing S], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.EveryPointCorrespondsToTilt V n S)
    (hCB : ∀ (n : ℕ) (S : Type u) [CommRing S], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceIffNearTeichmullerLift V n S)
    (hUL : ∀ (K Kb : Type u) [Field K] [Algebra Λ K] [Field Kb] [Algebra κ Kb], ExistsUntiltPointOfLiftOfBoundaryParameters V Λ K κ Kb hB)
    (hBΛ : ChartAxioms Λ) (hVΛ : VarietyProperties Λ) (hIΛ : IdealSheafProperties Λ) (hPΛ : ValuativePointProperties Λ) (hNΛ : NormalizedBlowupProperties Λ)
    (hBk : ChartAxioms κ) (hVk : VarietyProperties κ) (hIk : IdealSheafProperties κ) (hPk : ValuativePointProperties κ) (hNk : NormalizedBlowupProperties κ)
    (hAC : MonicPolynomialsHaveRoots V) (hF1 : BoundedSeminormsArePullbacks V κ)
    (K Kb : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra κ Kb] [FaithfulSMul κ Kb]
    (jj : ℕ) (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPairWithChartBasis V Λ K κ Kb t jj) (O' : PointSpace Λ K) (Ob : PointSpace κ Kb) (J : IdealSheaf Λ K) (Jb : IdealSheaf κ Kb)
    (hCoh : IsCoherentTiltPair T) (hM : T.IsMatchedIdealPair O' Ob J Jb) (hPo : T.IsConstantOnPolydiscs O' Ob J Jb)
    (P : UntiltPoint V Λ K t) (τP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V κ Kb) (R : Subalgebra Λ K) (Rb : Subalgebra κ Kb)
    (hCorr : T.Corresponds P τP) (hR : IsCenterOfUntiltPointIn (normalizedBlowup O' J) P R) (hRb : IsCenterOfTiltPointIn (normalizedBlowup Ob Jb) τP Rb)
    (hR1 : (1 : K) ∉ pullback T.F.X T.F.π R) :
    (∀ τP' ∈ tiltTube T (normalizedBlowup Ob Jb) Rb, ∃ P' ∈ untiltTube T (normalizedBlowup O' J) R, T.Corresponds P' τP') ∧
    (∀ P' ∈ untiltTube T (normalizedBlowup O' J) R, ∃ τP' ∈ tiltTube T (normalizedBlowup Ob Jb) Rb, T.Corresponds P' τP') := by
  have hNormalizedBlowupValCriterion : NormalizedBlowupValuativeCriterion Λ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.normalizedBlowupValuativeCriterion_of_properties Λ hBΛ hVΛ hNΛ hPΛ
  have hNCb : NormalizedBlowupValuativeCriterion κ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.normalizedBlowupValuativeCriterion_of_properties κ hBk hVk hNk hPk
  have hTL : ∀ (n : ℕ) (S : Type u) [CommRing S], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsUniqueTeichmullerLift (p := p) (O := O) n S :=
    fun n S _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsUniqueTeichmullerLift n S
  have hTeichmullerLiftIsChartLift : ∀ (n : ℕ) (S : Type u) [CommRing S], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TeichmullerLiftIsChartLift V n S :=
    fun n S _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.teichmullerLiftIsChartLift V n S
  have hTPt := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsTiltPointOfChartPoint V Λ K κ Kb
  obtain ⟨eqv, he, -⟩ := hTub hAC hF1 K Kb jj
    (⟨T, hCoh.1, hCoh.2⟩ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CoherentTiltPair V Λ K κ Kb t jj) O' Ob J Jb hM hPo
  have hM' := hM
  obtain ⟨⟨hO, hOb, hOC⟩, hJi, hcos, hJbi, hcosb, -⟩ := hM'
  have hRbb : (1 : Kb) ∉ pullback T.Fb.X T.Fb.π Rb := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPointCenter.one_notMem_pullback_of_isCenterOfTiltPointIn V T hIk hPk hOb hCorr hRb
  have e2 := he P τP R Rb ⟨hR.1, hR1⟩ ⟨hRb.1, hRbb⟩ hCorr hR hRb
  constructor
  · intro τP' hτ'
    obtain ⟨⟨hRbn, wb, hov, hwc⟩, wb2, hov2, hwbX, hπb, -⟩ := hτ'
    have hRe : wb.R = wb2.R := hov.1.trans hov2.1.symm
    obtain ⟨Rb₁, hRb₁, hdb⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.exists_dominates_of_mem_normalizedBlowup hRbn
    have hb₀ : (1 : Kb) ∉ pullback T.Fb.X T.Fb.π Rb₁ := by
      intro h; apply hRbb
      rw [hIk.pull_self T.Fb.var T.Fb.idl (hOb.1 hRb₁)] at h
      exact Submodule.subset_span ⟨Rb₁, hOb.1 hRb₁, hdb, h⟩
    obtain ⟨D, hD, hRb₁D, -⟩ := T.basisb Rb₁ (hOb.1 hRb₁) hb₀ Ob hOb hRb₁
    have cb₁ : wb.IsCentredAt Rb₁ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts.isCentredAt_of_dominates hwc hdb
    have hwt : wb ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.Fb (spec D.Rb) := ⟨hRe ▸ hwbX, hRe ▸ hπb, Rb₁, ⟨hRb₁D, hb₀⟩, cb₁⟩
    obtain ⟨τ, hτ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_isChartForm_of_mem_boundaryTube V T hBk hVk hIk (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsChartFormOfTiltPoint V Λ K κ Kb)
      hD hwt hov
    obtain ⟨P₁, j, hj₁, hcorr, -⟩ :=
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_isChartLift_corresponds_of_isChartForm V hAC hB hTL hTeichmullerLiftIsChartLift hCB (hUL K Kb) D τP' τ hτ
    obtain ⟨P', w, hj, hw, hwtz⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_mem_boundaryTube_of_isChartLift V T hBΛ hVΛ hIΛ hPΛ hD hj₁
    have hC' : T.Corresponds P' τP' := ⟨D, hD, j, τ, hj, hτ, hcorr⟩
    obtain ⟨hwX, hπw, R₀, ⟨hR₀D, -⟩, c₀⟩ := hwtz
    have hR₀O : R₀ ∈ O' := (hOC P' τP' R₀ Rb₁ hC' ⟨(T.chR D hD).2.1 hR₀D, w, hw, c₀⟩
      ⟨hOb.1 hRb₁, wb, hov, cb₁⟩).2 hRb₁
    have hWO : IsNormalVariety O' := hVΛ.openVar K O' T.F.X T.F.var hO ⟨R₀, hR₀O⟩
    have hpi := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_uniformizer_of_isChartLift V D P' j hj
    have hv0 : 0 < w.v ((D.πR : D.R) : K) := by rw [hw.2, hpi.1]; exact hpi.2.1
    have hv1 : w.v ((D.πR : D.R) : K) < 1 := by rw [hw.2, hpi.1]; exact hpi.2.2
    obtain ⟨R', hR'n, hc'⟩ := hNormalizedBlowupValCriterion K O' J w hWO hJi ⟨R₀, hR₀O, c₀⟩
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryHomeomorphismCoherent.idealNorm_pos_of_uniformizer_pos V T hIΛ hPΛ hWO hO hJi hcos hD hR₀D hR₀O c₀ hv0)
    obtain ⟨R₁, hR₁, hd⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.exists_dominates_of_mem_normalizedBlowup hR'n
    have eR : R₁ = R₀ :=
      hPΛ.cen_uniq T.F.var (hO.1 hR₁) (hO.1 hR₀O) (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts.isCentredAt_of_dominates hc' hd) c₀
    rw [eR] at hd
    have hR'b := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryHomeomorphismCoherent.one_notMem_pullback_of_uniformizer_lt_one V T hIΛ hPΛ hD hc' hR₀D c₀ hd.1 hv1
    have e1 := he P' τP' R' Rb ⟨hR'n, hR'b⟩ ⟨hRbn, hRbb⟩ hC' ⟨hR'n, w, hw, hc'⟩ ⟨hRbn, wb, hov, hwc⟩
    have hRR : R' = R := congrArg Subtype.val (eqv.injective (e1.trans e2.symm))
    subst hRR
    have hUC : IsCenterOfUntiltPointIn (normalizedBlowup O' J) P' R' := ⟨hR'n, w, hw, hc'⟩
    have hmem : P' ∈ untiltTube T (normalizedBlowup O' J) R' := ⟨hUC, w, hw, hwX, hπw, R₀, (T.chR D hD).2.1 hR₀D, c₀⟩
    exact ⟨P', hmem, hC'⟩
  · intro P' hP'
    obtain ⟨⟨hRn, w, hov, hwc⟩, w2, hov2, hwX, hπ, -⟩ := hP'
    have hRe : w.R = w2.R := hov.1.trans hov2.1.symm
    obtain ⟨R₁, hR₁, hd⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.exists_dominates_of_mem_normalizedBlowup hRn
    have hb₀ : (1 : K) ∉ pullback T.F.X T.F.π R₁ := by
      intro h; apply hR1
      rw [hIΛ.pull_self T.F.var T.F.idl (hO.1 hR₁)] at h
      exact Submodule.subset_span ⟨R₁, hO.1 hR₁, hd, h⟩
    obtain ⟨D, hD, hR₁D, -⟩ := T.basis R₁ (hO.1 hR₁) hb₀ O' hO hR₁
    have c₁ : w.IsCentredAt R₁ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts.isCentredAt_of_dominates hwc hd
    have hwt : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.F (spec D.R) := ⟨hRe ▸ hwX, hRe ▸ hπ, R₁, ⟨hR₁D, hb₀⟩, c₁⟩
    obtain ⟨j, hj⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_isChartLift_of_mem_boundaryTube V T hB hAC (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsChartLiftOfUntiltPoint_of_frobeniusLiftBase V Λ K κ Kb hB)
      hBΛ hVΛ hIΛ hD hwt hov
    obtain ⟨τP₁, τ, hτ₁, hcorr⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_isChartForm_corresponds_of_isChartLift V hAC hEveryPointCorrespondsToTilt hTPt D P' j hj
    obtain ⟨τP', wb, hτ, hovb, hwbt⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_mem_boundaryTube_of_isChartForm V T hBk hVk hIk hPk hD hτ₁
    have hC' : T.Corresponds P' τP' := ⟨D, hD, j, τ, hj, hτ, hcorr⟩
    obtain ⟨hwbX, hπb, Rb₀, ⟨hRb₀D, -⟩, cb₀⟩ := hwbt
    have hRb₀O : Rb₀ ∈ Ob := (hOC P' τP' R₁ Rb₀ hC' ⟨hO.1 hR₁, w, hov, c₁⟩
      ⟨(T.chRb D hD).2.1 hRb₀D, wb, hovb, cb₀⟩).1 hR₁
    have hWOb : IsNormalVariety Ob := hVk.openVar Kb Ob T.Fb.X T.Fb.var hOb ⟨Rb₀, hRb₀O⟩
    have htp := hτ.2.1
    have hvb0 : 0 < wb.v ((D.πRb : D.Rb) : Kb) := by
      rw [hovb.2, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_tiltUniformizer_of_isChartForm V D τP' τ hτ]
      exact_mod_cast (pos_iff_ne_zero.2 (fun h0 => htp.1 (V.eq_zero _ h0)))
    have hvb1 : wb.v ((D.πRb : D.Rb) : Kb) < 1 := by
      rw [hovb.2, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_tiltUniformizer_of_isChartForm V D τP' τ hτ]; exact_mod_cast htp.2
    obtain ⟨Rb', hRb'n, hcb⟩ := hNCb Kb Ob Jb wb hWOb hJbi ⟨Rb₀, hRb₀O, cb₀⟩
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryHomeomorphismCoherent.idealNorm_pos_of_tiltUniformizer_pos V T hIk hPk hWOb hOb hJbi hcosb hD hRb₀D hRb₀O cb₀ hvb0)
    obtain ⟨Rb₁, hRb₁, hdb⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.exists_dominates_of_mem_normalizedBlowup hRb'n
    have eR : Rb₁ = Rb₀ :=
      hPk.cen_uniq T.Fb.var (hOb.1 hRb₁) (hOb.1 hRb₀O) (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts.isCentredAt_of_dominates hcb hdb) cb₀
    rw [eR] at hdb
    have hRb'b := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryHomeomorphismCoherent.one_notMem_pullback_of_tiltUniformizer_lt_one V T hIk hPk hD hcb hRb₀D cb₀ hdb.1 hvb1
    have e1 := he P' τP' R Rb' ⟨hRn, hR1⟩ ⟨hRb'n, hRb'b⟩ hC' ⟨hRn, w, hov, hwc⟩ ⟨hRb'n, wb, hovb, hcb⟩
    have hRR : Rb' = Rb := congrArg Subtype.val (e1.symm.trans e2)
    subst hRR
    have hTC : IsCenterOfTiltPointIn (normalizedBlowup Ob Jb) τP' Rb' := ⟨hRb'n, wb, hovb, hcb⟩
    have hmem : τP' ∈ tiltTube T (normalizedBlowup Ob Jb) Rb' :=
      ⟨hTC, wb, hovb, hwbX, hπb, Rb₀, (T.chRb D hD).2.1 hRb₀D, cb₀⟩
    exact ⟨τP', hmem, hC'⟩

theorem exists_untiltPoint_mem_untiltTube_liesOver (V : PerfectCompleteValuation p O) {Λ κ : Type u} [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p]
    {K Kb : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra κ Kb] [FaithfulSMul κ Kb]
    {m : ℕ} {t : Fin m → Λ} {jj : ℕ} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPairWithChartBasis V Λ K κ Kb t jj)
    {red₀ : Λ →+* κ} {e : ℕ} {s₀ : Fin e → Λ} {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red₀ s₀ t φ)
    (hAC : MonicPolynomialsHaveRoots V) (hF1 : BoundedSeminormsArePullbacks V κ) (hOf : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.SeminormPointLiftsToUntiltPoint Λ t κ p)
    (hEveryPointCorrespondsToTilt : ∀ (n : ℕ) (S : Type u) [CommRing S], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.EveryPointCorrespondsToTilt V n S) (hTPt : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsTiltPointOfChartPoint V Λ K κ Kb)
    (hNCb : NormalizedBlowupValuativeCriterion κ) (hBΛ : ChartAxioms Λ) (hVΛ : VarietyProperties Λ) (hIΛ : IdealSheafProperties Λ) (hPΛ : ValuativePointProperties Λ)
    (hVk : VarietyProperties κ) (hIk : IdealSheafProperties κ) (hPk : ValuativePointProperties κ)
    {O' : PointSpace Λ K} {Ob : PointSpace κ Kb} {J : IdealSheaf Λ K} {Jb : IdealSheaf κ Kb} (hM : T.IsMatchedIdealPair O' Ob J Jb)
    {R : Subalgebra Λ K} (hRn : R ∈ normalizedBlowup O' J) (hR1 : (1 : K) ∉ pullback T.F.X T.F.π R) {w : LocalSeminorm Λ K} (hwR : w.R = ⊤)
    (hwc : w.IsCentredAt R) : ∃ P' ∈ untiltTube T (normalizedBlowup O' J) R, P'.LiesOver w := by
  obtain ⟨P, -, -, -, -, hU, -, hPw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondingPointExistence.exists_corresponds_liesOver_of_isCentredAt V T hB hAC hF1 hOf hEveryPointCorrespondsToTilt hTPt hNCb hBΛ hVΛ hIΛ hPΛ hVk
    hIk hPk hM hRn hR1 hwR hwc
  obtain ⟨R₀, hR₀, hd⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.exists_dominates_of_mem_normalizedBlowup hRn
  have htop : (⊤ : Subalgebra Λ K) ∈ T.F.X := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties.top_mem_of_isNormalVariety hBΛ T.F.var
  have htube : w ∈ T.F.tube T.F.X := by
    refine ⟨by rw [hwR]; exact htop, by rw [hwR]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.StratumLocalization.one_mem_idealSheaf_top T.F.var T.F.idl htop, R₀,
      hM.1.1.1 hR₀, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsSeminormCentredWithCharNorm.isCentredAt_of_dominates hwc hd⟩
  exact ⟨P, ⟨hU, w, hPw, htube⟩, hPw⟩

theorem exists_tiltPoint_mem_tiltTube_liesOver (V : PerfectCompleteValuation p O) {Λ κ : Type u} [CommRing Λ] [Field κ] [CharP κ p]
    {K Kb : Type u} [Field K] [Algebra Λ K] [Field Kb] [Algebra κ Kb] [FaithfulSMul κ Kb]
    {m : ℕ} {t : Fin m → Λ} {jj : ℕ} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPairWithChartBasis V Λ K κ Kb t jj)
    (hAC : MonicPolynomialsHaveRoots V) (hF1 : BoundedSeminormsArePullbacks V κ) (hBk : ChartAxioms κ)
    {O' : PointSpace Λ K} {Ob : PointSpace κ Kb} {J : IdealSheaf Λ K} {Jb : IdealSheaf κ Kb} (hM : T.IsMatchedIdealPair O' Ob J Jb)
    {Rb : Subalgebra κ Kb} (hRbn : Rb ∈ normalizedBlowup Ob Jb) {wb : LocalSeminorm κ Kb} (hwR : wb.R = ⊤)
    (hwc : wb.IsCentredAt Rb) : ∃ τP' ∈ tiltTube T (normalizedBlowup Ob Jb) Rb, τP'.LiesOver wb := by
  obtain ⟨Rb₀, hRb₀, hdb⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.exists_dominates_of_mem_normalizedBlowup hRbn
  have htop : (⊤ : Subalgebra κ Kb) ∈ T.Fb.X := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties.top_mem_of_isNormalVariety hBk T.Fb.var
  have htube : wb ∈ T.Fb.tube T.Fb.X := by
    refine ⟨by rw [hwR]; exact htop, by rw [hwR]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.StratumLocalization.one_mem_idealSheaf_top T.Fb.var T.Fb.idl htop, Rb₀,
      hM.1.2.1.1 hRb₀, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsSeminormCentredWithCharNorm.isCentredAt_of_dominates hwc hdb⟩
  obtain ⟨τP, hτw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsTiltPointOfTubePoint V κ hAC hF1 Kb jj T.Fb wb htube
    (fun a ha => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.localSeminorm_algebraMap_eq_one_of_ne_zero wb a ha)
  exact ⟨τP, ⟨⟨hRbn, wb, hτw, hwc⟩, wb, hτw, htube⟩, hτw⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.PrincipalityTransfer
