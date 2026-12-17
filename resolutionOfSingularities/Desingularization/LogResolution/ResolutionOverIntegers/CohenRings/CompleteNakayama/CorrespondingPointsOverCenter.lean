import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.BoundaryIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.IdealNormBoundsOfPullback
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.PointAtCenter
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.NormalizedBlowupCenter
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPointCenter
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable (V : PerfectCompleteValuation p O) {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
  {K Kb : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
  {m : ℕ} {t : Fin m → Λ} {jj : ℕ} (T : TiltPairWithChartBasis V Λ K kb Kb t jj)

theorem one_notMem_pullback_of_isCenterOfTiltPointIn (hIk : IdealSheafProperties kb) (hPk : ValuativePointProperties kb) {Ob : PointSpace kb Kb} {Jb : IdealSheaf kb Kb} (hOb : IsOpenSubspace Ob T.Fb.X)
    {P : UntiltPoint V Λ K t} {τP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V kb Kb} {Rb : Subalgebra kb Kb} (hc : T.Corresponds P τP)
    (ht : IsCenterOfTiltPointIn (normalizedBlowup Ob Jb) τP Rb) : (1 : Kb) ∉ pullback T.Fb.X T.Fb.π Rb := by
  obtain ⟨D, hD, j, τ, hj, hτ, hcorr⟩ := hc
  obtain ⟨hRbn, wb, hτw, hwbc⟩ := ht
  obtain ⟨Rb₀, hRb₀D, cb₀⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryHomeomorphismCoherent.exists_isCentredAt_of_isChartForm V hPk hτ hτw
  obtain ⟨Rb₁, hRb₁, hdb⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.exists_dominates_of_mem_normalizedBlowup hRbn
  have e : Rb₁ = Rb₀ := hPk.cen_uniq T.Fb.var (hOb.1 hRb₁) ((T.chRb D hD).2.1 hRb₀D)
    (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts.isCentredAt_of_dominates hwbc hdb) cb₀
  rw [e] at hdb
  have htp : IsTiltPoint V D.C τ := hτ.2.1
  have hvb1 : wb.v ((D.πRb : D.Rb) : Kb) < 1 := by
    rw [hτw.2, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_tiltUniformizer_of_isChartForm V D τP τ hτ]; exact_mod_cast htp.2
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryHomeomorphismCoherent.one_notMem_pullback_of_tiltUniformizer_lt_one V T hIk hPk hD hwbc hRb₀D cb₀ hdb.1 hvb1

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPointCenter

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondingPointExistence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable (V : PerfectCompleteValuation p O) {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
  {K Kb : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
  {m : ℕ} {t : Fin m → Λ} {jj : ℕ} (T : TiltPairWithChartBasis V Λ K kb Kb t jj)

theorem exists_corresponds_liesOver_of_isCentredAt {red₀ : Λ →+* kb} {e : ℕ} {s₀ : Fin e → Λ} {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s₀ t φ)
    (hAC : MonicPolynomialsHaveRoots V) (hF1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V kb) (hOf : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.SeminormPointLiftsToUntiltPoint Λ t kb p)
    (hEveryPointCorrespondsToTilt : ∀ (n : ℕ) (S : Type u) [CommRing S], EveryPointCorrespondsToTilt V n S) (hTPt : ExistsTiltPointOfChartPoint V Λ K kb Kb)
    (hNCb : NormalizedBlowupValuativeCriterion kb) (hBΛ : ChartAxioms Λ) (hVΛ : VarietyProperties Λ) (hIΛ : IdealSheafProperties Λ) (hPΛ : ValuativePointProperties Λ)
    (hVk : VarietyProperties kb) (hIk : IdealSheafProperties kb) (hPk : ValuativePointProperties kb)
    {O' : PointSpace Λ K} {Ob : PointSpace kb Kb} {J : IdealSheaf Λ K} {Jb : IdealSheaf kb Kb} (hM : T.IsMatchedIdealPair O' Ob J Jb)
    {R : Subalgebra Λ K} (hRn : R ∈ normalizedBlowup O' J) (hR1 : (1 : K) ∉ pullback T.F.X T.F.π R) {w : LocalSeminorm Λ K} (hwR : w.R = ⊤)
    (hwc : w.IsCentredAt R) :
    ∃ (P : UntiltPoint V Λ K t) (τP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V kb Kb) (Rb : Subalgebra kb Kb),
      (Rb ∈ normalizedBlowup Ob Jb ∧ (1 : Kb) ∉ pullback T.Fb.X T.Fb.π Rb) ∧
      T.Corresponds P τP ∧ IsCenterOfUntiltPointIn (normalizedBlowup O' J) P R ∧ IsCenterOfTiltPointIn (normalizedBlowup Ob Jb) τP Rb ∧ P.LiesOver w := by
  obtain ⟨⟨hO, hOb, hOC⟩, hJi, -, hJbi, hcosb, -⟩ := hM
  obtain ⟨R₀, hR₀, hd⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.exists_dominates_of_mem_normalizedBlowup hRn
  have hb₀ : (1 : K) ∉ pullback T.F.X T.F.π R₀ := by
    intro h; apply hR1
    rw [hIΛ.pull_self T.F.var T.F.idl (hO.1 hR₀)] at h
    exact Submodule.subset_span ⟨R₀, hO.1 hR₀, hd, h⟩
  obtain ⟨D, hD, hR₀D, -⟩ := T.basis R₀ (hO.1 hR₀) hb₀ O' hO hR₀
  obtain ⟨hw0, hw1, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterOnNormalizedBlowup.idealNorm_bounds_of_one_not_mem_pullback hPΛ hIΛ T.F hwR hwc (hO.1 hR₀) hd hR1
  have c₀ : w.IsCentredAt R₀ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsSeminormCentredWithCharNorm.isCentredAt_of_dominates hwc hd
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryHomeomorphismCoherent.idealNorm_boundaryIdeal_eq_uniformizer V T hIΛ hPΛ hD hR₀D c₀] at hw0 hw1
  have hDR : D.R ≤ R₀ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_of_mem_spec hR₀D
  have hwt : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.F (spec D.R) :=
    Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.mem_boundaryTube_of_v_lt_one hBΛ hVΛ hIΛ hPΛ T.F D.R _ (T.chR D hD).2.1 (T.chR D hD).2.2 (D.πR).2 w
      (by rw [hwR]; exact hBΛ.top (T.chR D hD).1.2.1) (fun f hf => (c₀.2 f (hDR hf)).1) hw0 hw1
  obtain ⟨P, hPw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_untiltPoint_liesOver_of_mem_boundaryTube V T hB hAC hF1 hOf hBΛ hVΛ hIΛ hD hwt
  obtain ⟨j, hj⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_isChartLift_of_mem_boundaryTube V T hB hAC (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsChartLiftOfUntiltPoint_of_frobeniusLiftBase V Λ K kb Kb hB)
    hBΛ hVΛ hIΛ hD hwt hPw
  obtain ⟨τP, τ, hτ, hcorr⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_isChartForm_corresponds_of_isChartLift V hAC hEveryPointCorrespondsToTilt hTPt D P j hj
  have hCD : D.Corresponds V P τP := ⟨j, τ, hj, hτ, hcorr⟩
  obtain ⟨wb, hτw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_liesOver_of_seminorm_le_one V τP (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_algebraMap_le_one_of_isChartForm V D τP τ hτ)
  obtain ⟨Rb₀, hRb₀D, cb₀⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryHomeomorphismCoherent.exists_isCentredAt_of_isChartForm V hPk hτ hτw
  have hRb₀O : Rb₀ ∈ Ob := (hOC P τP R₀ Rb₀ ⟨D, hD, hCD⟩ ⟨hO.1 hR₀, w, hPw, c₀⟩
    ⟨(T.chRb D hD).2.1 hRb₀D, wb, hτw, cb₀⟩).1 hR₀
  have hWOb : IsNormalVariety Ob := hVk.openVar Kb Ob T.Fb.X T.Fb.var hOb ⟨Rb₀, hRb₀O⟩
  have htp : IsTiltPoint V D.C τ := hτ.2.1
  have hvb0 : 0 < wb.v ((D.πRb : D.Rb) : Kb) := by
    rw [hτw.2, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_tiltUniformizer_of_isChartForm V D τP τ hτ]
    exact_mod_cast (pos_iff_ne_zero.2 (fun h0 => htp.1 (V.eq_zero _ h0)))
  have hvb1 : wb.v ((D.πRb : D.Rb) : Kb) < 1 := by
    rw [hτw.2, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_tiltUniformizer_of_isChartForm V D τP τ hτ]; exact_mod_cast htp.2
  obtain ⟨Rb, hRbn, hcb⟩ := hNCb Kb Ob Jb wb hWOb hJbi ⟨Rb₀, hRb₀O, cb₀⟩
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryHomeomorphismCoherent.idealNorm_pos_of_tiltUniformizer_pos V T hIk hPk hWOb hOb hJbi hcosb hD hRb₀D hRb₀O cb₀ hvb0)
  obtain ⟨Rb₁, hRb₁, hdb⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.exists_dominates_of_mem_normalizedBlowup hRbn
  have e : Rb₁ = Rb₀ := hPk.cen_uniq T.Fb.var (hOb.1 hRb₁) (hOb.1 hRb₀O) (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts.isCentredAt_of_dominates hcb hdb) cb₀
  rw [e] at hdb
  exact ⟨P, τP, Rb, ⟨hRbn, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryHomeomorphismCoherent.one_notMem_pullback_of_tiltUniformizer_lt_one V T hIk hPk hD hcb hRb₀D cb₀ hdb.1 hvb1⟩, ⟨D, hD, hCD⟩,
    ⟨hRn, w, hPw, hwc⟩, ⟨hRbn, wb, hτw, hcb⟩, hPw⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondingPointExistence
