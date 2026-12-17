import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.TeichmullerPartner
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartCorrespondenceTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltAffineSupremum
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.UntiltPairOfTiltPair
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltReesConditionOfTilt
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field kb]
  [CharP kb p] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
  {red₀ : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltReesConditionOfTilt.untiltReesCondition_of_tiltReesCondition_teichmuller (V : PerfectCompleteValuation p O) (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s t φ) (hVT : TiltIntegralClosureOfNormBound V Λ kb hB)
    (hAC : MonicPolynomialsHaveRoots V) (hF1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V kb)
    (red : Λ →+* kb) (hred : Function.Surjective red) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb)
    (hRC : IsReductionCompatible V red D) (T : Finset K) (Tb : Finset Kb) (hchb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.Rb)
    (hMP : D.IsMatchedWithPolyCondition V t T Tb)
    (τ₁ τ₂ : TiltPoint V kb Kb) (σ₁ σ₂ : D.S →+* O) (hσ₁ : D.IsChartForm V τ₁ σ₁) (hσ₂ : D.IsChartForm V τ₂ σ₂)
    (P₁ P₂ : UntiltPoint V Λ K t) (j₁ j₂ : D.S →+* WittVector p O) (hP₁ : D.IsChartLift V P₁ j₁)
    (hP₂ : D.IsChartLift V P₂ j₂)
    (hj₁ : IsTeichmullerLift D.C σ₁ j₁) (hj₂ : IsTeichmullerLift D.C σ₂ j₂) (hC₁ : D.Corresponds V P₁ τ₁) (hC₂ : D.Corresponds V P₂ τ₂)
    (hPPT : TiltReesCondition D.Rb Tb τ₁ τ₂) : UntiltReesCondition D.R T P₁ P₂ := by
  obtain ⟨hTR, hTbR, -, -, ⟨M₀, cT, hcT, hcTR⟩, hπTb, hH1, -⟩ := hMP
  intro d h hh hi hlt
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ι ⟨h, hh⟩)
  obtain ⟨e, c, hup⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltCorrespondence.untiltNormPowEqTiltNorm V D.n D.S D.C s (M₀ * d + 1)
  have hQ : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  obtain ⟨cb, y, hcb⟩ := (D.modπb ((M₀ * d + 1) * p ^ e)).1 c
  obtain ⟨sb, hsb⟩ := Ideal.Quotient.mk_surjective (D.ιb cb)
  have key : ∀ (τP : TiltPoint V kb Kb) (τ : D.S →+* O) (P : UntiltPoint V Λ K t) (jτ : D.S →+* WittVector p O),
      D.IsChartForm V τP τ →
      D.IsChartLift V P jτ → IsTeichmullerLift D.C τ jτ → D.Corresponds V P τP →
      (P.seminorm h ≤ untiltMaxNorm P T ^ d → τP.seminorm cb ≤ tiltMaxNorm τP Tb ^ (d * p ^ e)) ∧
      (P.seminorm h < untiltMaxNorm P T ^ d → τP.seminorm cb < tiltMaxNorm τP Tb ^ (d * p ^ e)) ∧
      (τP.seminorm cb < tiltMaxNorm τP Tb ^ (d * p ^ e) → P.seminorm h < untiltMaxNorm P T ^ d) := by
    intro τP τ P jτ hτ hP hjτ hCU
    have htp : IsTiltPoint V D.C τ := hτ.2.1
    have hE0 := hup τ jτ htp hjτ
    have hmc := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart.max_v_eq_max_of_sub_eq_mul V (a := τ c) (b := τ sb)
      (e := boundaryMonomialAt D.C τ ^ ((M₀ * d + 1) * p ^ e))
      (y := τ y) (r := V.v (boundaryMonomialAt D.C τ) ^ ((M₀ * d + 1) * p ^ e)) (by
        have h1 := hcb
        rw [← hsb, ← map_sub] at h1
        have h2 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart.apply_eq_of_quotient_mk_eq D τ h1
        unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial at h2
        rw [map_sub, map_mul, map_pow, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart.apply_prod_pow_exponent_eq_boundaryMonomialAt] at h2
        exact h2) (by rw [map_pow])
    have hv : P.seminorm h = (untiltNorm V (jτ (D.C.definingEquation p)) (jτ s) : ℝ) :=
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_affineRing_eq_untiltNorm_of_isChartLift V D P jτ hP ⟨h, hh⟩ s hs
    have hvb : τP.seminorm (cb : Kb) = (V.v (τ sb) : ℝ) :=
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_tiltAffineRing_eq_of_isChartForm V D τP τ hτ cb sb hsb
    obtain ⟨hπ, -, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_uniformizer_of_isChartLift V D P jτ hP
    have hπu : untiltNorm V (jτ (D.C.definingEquation p)) (jτ (∏ i, D.C.coord i ^ D.C.α i)) = V.v (boundaryMonomialAt D.C τ) := by
      rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart.isTeichmullerLift_apply_prod_pow_exponent D τ jτ hjτ]
      exact (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hP.2.2.1).1 _
    have hwU := seminorm_uniformizer_pow_le_untiltMaxNorm D P jτ hP T hTR M₀ cT hcT hcTR
    rw [hπ, hπu] at hwU
    rw [← hH1 P τP hCU, hv, hvb]
    have hw0 : (0 : ℝ) < V.v (boundaryMonomialAt D.C τ) := by
      exact_mod_cast pos_iff_ne_zero.2 (fun h0 => htp.1 (V.eq_zero _ h0))
    have hw1 : (V.v (boundaryMonomialAt D.C τ) : ℝ) < 1 := by exact_mod_cast htp.2
    have hE : max (V.v (τ sb) : ℝ) ((V.v (boundaryMonomialAt D.C τ) : ℝ) ^ ((M₀ * d + 1) * p ^ e)) =
        (max (untiltNorm V (jτ (D.C.definingEquation p)) (jτ s) : ℝ) ((V.v (boundaryMonomialAt D.C τ) : ℝ) ^ (M₀ * d + 1))) ^ p ^ e := by
      have := hmc.symm.trans hE0.symm
      exact_mod_cast this
    exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair.pow_bounds_of_max_eq_max_pow _ _ _ _ M₀ d (p ^ e) hQ hw0 hw1 hwU (by positivity) hE
  have hicl : (cb : Kb) ∈ idealIntegralClosure D.Rb ((Submodule.span D.Rb (Tb : Set Kb) ^ (d * p ^ e) :
      Submodule D.Rb Kb) : Set Kb) := by
    refine hVT hAC hF1 K Kb red D Tb (d * p ^ e) cb hchb hred hRC hTbR hπTb cb.2 ?_
    intro τP τ hτ
    obtain ⟨P, jτ, hP, hjτ, hCU, -, -⟩ := exists_isChartLift_isTeichmullerLift V hB hAC D τP τ hτ
    exact (key τP τ P jτ hτ hP hjτ hCU).1 (seminorm_le_untiltMaxNorm_pow_of_mem_idealIntegralClosure D P jτ hP T hTR d h hh hi)
  have h1 := (key τ₁ σ₁ P₁ j₁ hσ₁ hP₁ hj₁ hC₁).2.1 hlt
  have h2 := hPPT (d * p ^ e) cb cb.2 hicl h1
  exact (key τ₂ σ₂ P₂ j₂ hσ₂ hP₂ hj₂ hC₂).2.2 h2

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltReesConditionOfTilt
