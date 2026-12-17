import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SupNormOnBallPowers
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.UntiltMaxNormOnBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.UntiltSupNormOnBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartCorrespondenceTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.TwistedValuations end Desingularization.LogResolution.ExistenceOfResolution.Denominators.TwistedValuations


namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupNormOnBall end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupNormOnBall
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ElementarySymmetricValuation end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ElementarySymmetricValuation
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormOnBall end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormOnBall
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.TeichmullerSupNorm
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ElementarySymmetricValuation Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormOnBall NNReal Polynomial
universe u

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable (V : PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.TeichmullerSupNorm.v_monomial_lt_one_of_isTiltPoint {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {τ : S →+* O} (htp : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTiltPoint V C τ) (γ : Fin n → ℕ)
    (hγ1 : ∀ i ∈ C.xs, 1 ≤ γ i) : V.v (∏ i, τ (C.coord i) ^ γ i) < 1 := by
  classical
  have hex : ∃ i, C.α i ≠ 0 ∧ V.v (τ (C.coord i)) < 1 := by
    by_contra hne
    push Not at hne
    apply (lt_irrefl (1 : ℝ≥0))
    have h1 : V.v (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt C τ) = 1 := by
      unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt
      rw [map_prod]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [map_pow]
      by_cases hi : C.α i = 0
      · rw [hi, pow_zero]
      · rw [le_antisymm (V.le_one _) (hne i hi), one_pow]
    calc (1 : ℝ≥0) = V.v (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt C τ) := h1.symm
      _ < 1 := htp.2
  obtain ⟨i, hαi, hvi⟩ := hex
  have hi : i ∈ C.xs := by
    by_contra h; exact hαi (C.α_zero i h)
  rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  calc V.v (τ (C.coord i) ^ γ i) * ∏ l ∈ Finset.univ.erase i, V.v (τ (C.coord l) ^ γ l)
      ≤ V.v (τ (C.coord i) ^ γ i) * 1 := by
        exact mul_le_mul_of_nonneg_left
          (Finset.prod_le_one' fun l _ => by rw [map_pow]; exact pow_le_one₀ zero_le (V.le_one _)) zero_le
    _ = V.v (τ (C.coord i)) ^ γ i := by rw [mul_one, map_pow]
    _ ≤ V.v (τ (C.coord i)) := pow_le_of_le_one zero_le (V.le_one _) (by have := hγ1 i hi; omega)
    _ < 1 := hvi

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.TeichmullerSupNorm.supNormOnBall_eq_teichmullerLift (hN : UntiltNormIsValuation V) (hU : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DistIsSymmetricUltrametric V n S) (hAC : MonicPolynomialsHaveRoots V) {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S}
    {j : S →+* WittVector p O} {τ₀ : Fin n → O} (hl : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀) (hd : IsDistinguished V (j (C.definingEquation p)))
    {τ : S →+* O} {jτ : S →+* WittVector p O} (htp : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTiltPoint V C τ) (hT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTeichmullerLift C τ jτ) (hS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DefinesSamePoint j jτ (C.definingEquation p))
    (γ : Fin n → ℕ) (hγ1 : ∀ i ∈ C.xs, 1 ≤ γ i) (hγ0 : ∀ i ∉ C.xs, γ i = 0) (x : S) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.supNormOnBall V C j (untiltNorm V (j (C.definingEquation p)) (j (∏ i, C.coord i ^ γ i))) x =
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.supNormOnBall V C jτ (V.v (∏ i, τ (C.coord i) ^ γ i)) x := by
  obtain ⟨hlτ, hdτ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.teichmullerLiftIsChartLift V n S C τ jτ htp hT
  have hc : ∀ s, jτ s - j s ∈ Ideal.span {j (C.definingEquation p)} := fun s => by
    have := (Ideal.neg_mem_iff _).2 (hS.2 s); rwa [neg_sub] at this
  have hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j jτ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall.isNear_of_sub_mem_span V (fun s => by rw [hS.1]; exact hc s)
  have hd0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j jτ = 0 := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance
    refine le_antisymm (Finset.sup_le fun i _ => ?_) zero_le
    rw [((hN _ hdτ).2.2.2.2.1 _).2 (by rw [hS.1]; exact hc _), zero_div]
  have hrad : untiltNorm V (j (C.definingEquation p)) (j (∏ i, C.coord i ^ γ i)) = V.v (∏ i, τ (C.coord i) ^ γ i) :=
    untiltNorm_prod_pow_eq_valuation_of_isTeichmullerLift V hN hd htp hT hS γ hγ0
  have hr1 : V.v (∏ i, τ (C.coord i) ^ γ i) < 1 := v_monomial_lt_one_of_isTiltPoint V htp γ hγ1
  rw [hrad]
  refine supNormOnBall_congr V (fun c τc hlc hdc => ?_) x
  exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall.mem_ball_iff_of_chartDistance_le V hU hAC hl hlτ hd hdτ hsc (by rw [hd0]; exact zero_le) hr1 hlc hdc).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.TeichmullerSupNorm.exists_supNormOnBall_pow_eq_teichmuller (hAC : MonicPolynomialsHaveRoots V) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (h : S) (γ : Fin n → ℕ)
    (hγ1 : ∀ i ∈ C.xs, 1 ≤ γ i) (hγ0 : ∀ i ∉ C.xs, γ i = 0) (m : ℕ) :
    ∃ (s : ℕ) (c : Finset S), ∀ (j : S →+* WittVector p O) (τ₀ : Fin n → O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀ → IsDistinguished V (j (C.definingEquation p)) →
      ∀ (τ' : S →+* O) (jτ' : S →+* WittVector p O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTiltPoint V C τ' → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTeichmullerLift C τ' jτ' → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DefinesSamePoint j jτ' (C.definingEquation p) →
      (max (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.supNormOnBall V C j (untiltNorm V (j (C.definingEquation p)) (j (∏ i, C.coord i ^ γ i))) h)
          (untiltNorm V (j (C.definingEquation p)) (j (∏ i, C.coord i ^ C.α i)) ^ m)) ^ (p ^ s) =
        max (c.sup fun c' => V.v (τ' c')) (untiltNorm V (j (C.definingEquation p)) (j (∏ i, C.coord i ^ C.α i)) ^ (m * p ^ s)) := by
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  obtain ⟨s, c, hc⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltCorrespondence.supBallNormPowEqTiltMaxNorm V n S hAC C h m γ hγ1 hγ0
  refine ⟨s, c, fun j τ₀ hl hd τ' jτ' htp hT hS => ?_⟩
  have hx : untiltNorm V (j (C.definingEquation p)) (j (∏ i, C.coord i ^ C.α i)) = V.v (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt C τ') :=
    untiltNorm_prod_pow_eq_valuation_of_isTeichmullerLift V hN hd htp hT hS C.α C.α_zero
  rw [supNormOnBall_eq_teichmullerLift V hN (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltCorrespondence.distIsSymmetricUltrametric V n S) hAC hl hd htp hT hS γ hγ1 hγ0 h, hx]
  exact hc τ' jτ' htp hT

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.TeichmullerSupNorm
