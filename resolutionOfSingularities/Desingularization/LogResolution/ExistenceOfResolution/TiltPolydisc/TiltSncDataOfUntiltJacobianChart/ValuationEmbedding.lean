import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.CenterNormalLocal
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.DominatingValuationRing
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.JacobianChartSetting
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotientMap
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.PullbackGenerators
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltEmbeddingUnique.UntiltPointFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.SeminormCenteredWithBoundaryNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionFieldNormTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOverSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOverSeminormSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.ValuationEmbedding
section
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.exists_eq_of_fractionFieldNorm_le_one (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) [IsDomain O] (c : FractionRing O) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.fractionFieldNorm V c ≤ 1) :
    ∃ o : O, c = algebraMap O (FractionRing O) o := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.fractionFieldNorm at h
  have hb : ((IsLocalization.sec (nonZeroDivisors O) c).2 : O) ≠ 0 :=
    nonZeroDivisors.ne_zero (IsLocalization.sec (nonZeroDivisors O) c).2.2
  have hb0 : V.v ((IsLocalization.sec (nonZeroDivisors O) c).2 : O) ≠ 0 :=
    fun h0 => hb (V.eq_zero _ h0)
  have hle : V.v (IsLocalization.sec (nonZeroDivisors O) c).1
      ≤ V.v ((IsLocalization.sec (nonZeroDivisors O) c).2 : O) := by
    rwa [div_le_one (pos_iff_ne_zero.2 hb0)] at h
  obtain ⟨o, ho⟩ := V.dvd_of_le _ _ hle
  refine ⟨o, ?_⟩
  have e := IsLocalization.sec_spec (nonZeroDivisors O) c
  rw [ho, map_mul, mul_comm] at e
  have hb' : algebraMap O (FractionRing O) ((IsLocalization.sec (nonZeroDivisors O) c).2 : O) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O _)).2 hb
  exact mul_left_cancel₀ hb' e

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.exists_valuation_embedding (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] (hBk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb) (hVk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties kb) (hNk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties kb) (hPA : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsSeminormCentredWithBoundaryNorm kb) (hTP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOverSeminorm V kb)
    (hkb : ∀ (Kb : Type u) [Field Kb] [Algebra kb Kb] (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm kb Kb) (a : kb),
      w.v (algebraMap kb Kb a) = (V.v (algebraMap kb O a) : ℝ)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.ExistsValuationEmbedding V Λ kb := by
  intro K Kb _ _ _ _ _ _ jj F Fb red D T Tb P τP R Rb S' _ C' L Lb A' σ' z δ f₀ Del μ hH
  haveI : IsDomain O := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltEmbeddingUnique.isDomain_valuationRing V
  have hpi := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.tilt_pullback_generated_by_boundary V Λ kb K Kb jj F Fb red D T Tb P τP R Rb S' C' L Lb A' σ' z δ f₀ Del μ hH
  obtain ⟨hAC, hF1, hset, -, -, -, h3⟩ := hH
  obtain ⟨-, -, -, -, -, hchRb, hXRb, -, -, -, -, -, hCorr, -, hTC⟩ := hset
  obtain ⟨fo, hTb, -⟩ := h3
  have hvarW := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.normalized_blowup_variety_and_point hBk hVk hNk D.Rb hchRb Tb hTb Rb hTC.1).1
  have hDR : D.Rb ≤ Rb := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.le_of_mem_normalized_blowup hTC.1
  obtain ⟨R0, hR0, hd⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.dominates_center_of_mem_normalized_blowup hTC.1
  obtain ⟨hRbW, w₀, hov, hc₀⟩ := hTC
  obtain ⟨j, τ, -, ⟨hsub, -, htilt, hη⟩, -⟩ := hCorr
  have hπv : w₀.v ((D.πRb : D.Rb) : Kb) < 1 := by
    rw [hov.2]
    have e := hη D.πRb _ D.hπb.symm
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint.seminorm
    rw [dif_pos (hsub D.πRb), e, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.fractionFieldNorm_algebraMap]
    have : τ (∏ i, D.C.coord i ^ D.C.α i) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C τ := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer, map_prod, map_pow]
    rw [this]
    exact_mod_cast htilt.2
  have hπnu : ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn Rb ((D.πRb : D.Rb) : Kb) := ((hc₀.2 _ (hDR D.πRb.2)).2).1 hπv
  have h1 : (1 : Kb) ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback Fb.X Fb.π Rb := by
    rw [hpi]
    intro h1
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h1
    have hr' : (r : Kb) * ((D.πRb : D.Rb) : Kb) = 1 := hr
    apply hπnu
    refine ⟨hDR D.πRb.2, right_ne_zero_of_mul_eq_one hr', ?_⟩
    rw [inv_eq_of_mul_eq_one_left hr']
    exact r.2
  obtain ⟨w, hwtop, hwc, -, -⟩ := hPA Kb jj Fb _ Rb hvarW hRbW ⟨R0, hXRb hR0, hd⟩ h1
  have htube : w ∈ Fb.tube Fb.X := by
    refine ⟨by rw [hwtop]; exact hVk.top Fb.var, ?_, R0, hXRb hR0, ?_⟩
    · obtain ⟨S, -, hSA, ⟨f, hfS, hf0⟩, hS⟩ := Fb.idl D.Rb hchRb (fun R' hR' => hXRb hR')
      rw [hwtop, hS ⊤ (hBk.top hchRb.2.1)]
      have : (⟨f⁻¹, trivial⟩ : (⊤ : Subalgebra kb Kb)) • f = 1 := inv_mul_cancel₀ hf0
      rw [← this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hfS)
    · refine ⟨by rw [hwtop]; exact le_top, fun f hf => ⟨(hwc.2 f (hd.1 hf)).1, ?_⟩⟩
      constructor
      · intro hlt hU
        exact ((hwc.2 f (hd.1 hf)).2.1 hlt) ⟨hd.1 hf, hU.2.1, hd.1 hU.2.2⟩
      · intro hnU
        exact (hwc.2 f (hd.1 hf)).2.2 (hd.2 ⟨hf, hnU⟩).2
  obtain ⟨τP', -, hover⟩ := hTP hAC hF1 Kb jj Fb w htube (fun a => hkb Kb w a)
  have hle : (⊤ : Subalgebra kb Kb) ≤ τP'.R := by rw [← hover.1, hwtop]
  refine ⟨τP'.η.comp ((Subalgebra.inclusion hle).toRingHom.comp
    (Subalgebra.topEquiv (R := kb) (A := Kb)).symm.toAlgHom.toRingHom), fun x hx => ?_⟩
  have hxv : τP'.seminorm x = (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.fractionFieldNorm V (τP'.η ⟨x, hle trivial⟩) : ℝ) := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint.seminorm
    rw [dif_pos (hle trivial)]
  have hw1 := (hwc.2 x hx).1
  rw [hover.2, hxv] at hw1
  obtain ⟨o, ho⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.exists_eq_of_fractionFieldNorm_le_one V _ (by exact_mod_cast hw1)
  refine ⟨o, ho, fun hnu => ?_⟩
  have hlt := (hwc.2 x hx).2.2 hnu.2
  rw [hover.2, hxv, ho, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.fractionFieldNorm_algebraMap] at hlt
  exact_mod_cast hlt

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.ValuationEmbedding
