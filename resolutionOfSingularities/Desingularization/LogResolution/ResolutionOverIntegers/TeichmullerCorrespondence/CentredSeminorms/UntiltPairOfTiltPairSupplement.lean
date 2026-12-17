import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.ValuationOfLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MatchedPolynomialConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLiftPerfectRing
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltNormPowerEqTiltNorm.UntiltNormPowerEqTiltNorm
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltReesConditionOfTilt.TeichmullerLiftPairing
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.MaxSeminormUntiltBoundSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.UntiltPairOfTiltPair
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ChartSeminormTransferSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionFieldNormTransferSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerApproximation
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.UntiltPairOfTiltPairSupplement
section
open NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [CommRing kb] [Field Kb]
  [Algebra kb Kb] [FaithfulSMul kb Kb] [Algebra Λ (WittVector p O)] [Algebra kb O]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair.untiltPair_of_tiltPair_of_corresponds (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hVT : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltIntegralClosureOfNormBound V Λ kb) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (hF1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V)
    (red : Λ →+* kb) (hred : Function.Surjective red) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (hRC : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsReductionCompatible V red D)
    (T : Finset K) (Tb : Finset Kb) (hchb : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.Rb) (hMP : D.IsMatchedWithPolyCondition V T Tb)
    (τ₁ τ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (σ₁ σ₂ : D.S →+* O) (hσ₁ : D.IsChartTiltOf V τ₁ σ₁) (hσ₂ : D.IsChartTiltOf V τ₂ σ₂)
    (P₁ P₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (j₁ j₂ : D.S →+* WittVector p O) (hP₁ : D.IsChartLiftOf V P₁ j₁) (hP₂ : D.IsChartLiftOf V P₂ j₂)
    (hj₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift D.C σ₁ j₁) (hj₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift D.C σ₂ j₂) (hC₁ : D.Corresponds V P₁ τ₁) (hC₂ : D.Corresponds V P₂ τ₂)
    (hPPT : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltReesCondition D.Rb Tb τ₁ τ₂) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltReesCondition D.R T P₁ P₂ := by
  obtain ⟨hTR, hTbR, -, -, ⟨M₀, cT, hcT, hcTR⟩, hπTb, hH1, -⟩ := hMP
  intro d h hh hi hlt
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ι ⟨h, hh⟩)
  obtain ⟨e, c, hup⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltNorm_pow_eq_tiltNorm V D.n D.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_unique_teichmuller_lift_of_perfectRing p D.n D.S) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.hasTeichmullerApproximation V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V)
    D.C s (M₀ * d + 1)
  have hQ : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  obtain ⟨cb, y, hcb⟩ := (D.modπb ((M₀ * d + 1) * p ^ e)).1 c
  obtain ⟨sb, hsb⟩ := Ideal.Quotient.mk_surjective (D.ιb cb)
  have key : ∀ (τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (τ : D.S →+* O) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (jτ : D.S →+* WittVector p O),
      D.IsChartTiltOf V τP τ → D.IsChartLiftOf V P jτ → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift D.C τ jτ → D.Corresponds V P τP →
      (P.seminorm h ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T ^ d → τP.seminorm cb ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm τP Tb ^ (d * p ^ e)) ∧
      (P.seminorm h < _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T ^ d → τP.seminorm cb < _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm τP Tb ^ (d * p ^ e)) ∧
      (τP.seminorm cb < _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm τP Tb ^ (d * p ^ e) → P.seminorm h < _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T ^ d) := by
    intro τP τ P jτ hτ hP hjτ hCU
    have htp : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V D.C τ := hτ.2.2.1
    have hE0 := hup τ jτ htp hjτ
    have hmc := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.max_v_eq_max_v_of_sub_eq_mul V (a := τ c) (b := τ sb) (e := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C τ ^ ((M₀ * d + 1) * p ^ e))
      (y := τ y) (r := V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C τ) ^ ((M₀ * d + 1) * p ^ e)) (by
        have h1 := hcb
        rw [← hsb, ← map_sub] at h1
        have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.apply_eq_apply_of_mk_eq_mk D τ h1
        rw [map_sub, map_mul, map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.map_prod_coord_pow_eq_tiltUniformizer] at h2
        exact h2) (by rw [map_pow])
    have hv : P.seminorm h = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (jτ (D.C.equation p)) (jτ s) : ℝ) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.valuation_of_lift V D P jτ hP ⟨h, hh⟩ s hs
    have hvb : τP.seminorm (cb : Kb) = (V.v (τ sb) : ℝ) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.seminorm_eq_v_of_isChartTiltOf V D τP τ hτ cb sb hsb
    obtain ⟨hπ, -, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.valuation_of_lift_uniformizer V D P jτ hP
    have hπu : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (jτ (D.C.equation p)) (jτ (∏ i, D.C.coord i ^ D.C.α i)) = V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C τ) := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction.map_prod_coord_pow_eq_teichmuller_tiltUniformizer D τ jτ hjτ]; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hP.2.2.2.1).1 _
    have hwU := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair.seminorm_untiltUniformizer_pow_le_maxSeminorm D P jτ hP T hTR M₀ cT hcT hcTR
    rw [hπ, hπu] at hwU
    rw [← hH1 P τP hCU, hv, hvb]
    have hw0 : (0 : ℝ) < V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C τ) := by
      exact_mod_cast pos_iff_ne_zero.2 (fun h0 => htp.1 (V.eq_zero _ h0))
    have hw1 : (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C τ) : ℝ) < 1 := by exact_mod_cast htp.2
    have hE : max (V.v (τ sb) : ℝ) ((V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C τ) : ℝ) ^ ((M₀ * d + 1) * p ^ e)) =
        (max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (jτ (D.C.equation p)) (jτ s) : ℝ) ((V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C τ) : ℝ) ^ (M₀ * d + 1))) ^ p ^ e := by
      have := hmc.symm.trans hE0.symm
      exact_mod_cast this
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair.pow_bounds_of_max_eq_max_pow _ _ _ _ M₀ d (p ^ e) hQ hw0 hw1 hwU (by positivity) hE
  have hicl : (cb : Kb) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure D.Rb ((Submodule.span D.Rb (Tb : Set Kb) ^ (d * p ^ e) : Submodule D.Rb Kb) : Set Kb) := by
    refine hVT hAC hF1 K Kb red D Tb (d * p ^ e) cb hchb hred hRC hTbR hπTb cb.2 ?_
    intro τP τ hτ
    obtain ⟨P, jτ, hP, hjτ, hCU, -, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair.exists_untiltPoint_isChartLiftOf_of_isChartTiltOf V hAC red D hRC τP τ hτ
    exact (key τP τ P jτ hτ hP hjτ hCU).1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair.seminorm_le_maxSeminorm_pow_of_mem_idealIntegralClosure D P jτ hP T hTR d h hh hi)
  have h1 := (key τ₁ σ₁ P₁ j₁ hσ₁ hP₁ hj₁ hC₁).2.1 hlt
  have h2 := hPPT (d * p ^ e) cb cb.2 hicl h1
  exact (key τ₂ σ₂ P₂ j₂ hσ₂ hP₂ hj₂ hC₂).2.2 h2

end
end

end Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.UntiltPairOfTiltPairSupplement
