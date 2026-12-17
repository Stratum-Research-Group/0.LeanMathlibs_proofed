import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.UntiltSupNormOnBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TeichmullerLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.UntiltMaxNormOnBall
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ElementarySymmetricValuation end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ElementarySymmetricValuation
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupNormOnBall end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupNormOnBall
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormOnBall
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall NNReal
universe u

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable (V : PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormOnBall.monomialPow (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (N : ℕ) : S := ∏ i, C.coord i ^ (N * C.α i)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormOnBall.supNormOnBall_congr {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {j j' : S →+* WittVector p O} {r r' : ℝ≥0}
    (h : ∀ (c : S →+* WittVector p O) τc, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C c τc → IsDistinguished V (c (C.definingEquation p)) →
      ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j c ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j c ≤ r) ↔ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j' c ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j' c ≤ r'))) (x : S) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.supNormOnBall V C j r x = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.supNormOnBall V C j' r' x := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.supNormOnBall
  congr 1
  ext y
  constructor
  · rintro ⟨c, τc, hl, hd, hs, hdd, rfl⟩
    obtain ⟨h1, h2⟩ := (h c τc hl hd).1 ⟨hs, hdd⟩
    exact ⟨c, τc, hl, hd, h1, h2, rfl⟩
  · rintro ⟨c, τc, hl, hd, hs, hdd, rfl⟩
    obtain ⟨h1, h2⟩ := (h c τc hl hd).2 ⟨hs, hdd⟩
    exact ⟨c, τc, hl, hd, h1, h2, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormOnBall.prod_pow_mul_exponent_eq_boundaryMonomialAt_pow (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (τ : S →+* O) (N : ℕ) :
    ∏ i, τ (C.coord i) ^ (N * C.α i) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt C τ ^ N := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_mul, mul_comm]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormOnBall.untiltNorm_prod_pow_eq_valuation_of_isTeichmullerLift (hN : UntiltNormIsValuation V) {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {j : S →+* WittVector p O} (hd : IsDistinguished V (j (C.definingEquation p)))
    {τ : S →+* O} {jτ : S →+* WittVector p O} (htp : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTiltPoint V C τ) (hT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTeichmullerLift C τ jτ) (hS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DefinesSamePoint j jτ (C.definingEquation p))
    (γ : Fin n → ℕ) (hγ0 : ∀ i ∉ C.xs, γ i = 0) :
    untiltNorm V (j (C.definingEquation p)) (j (∏ i, C.coord i ^ γ i)) = V.v (∏ i, τ (C.coord i) ^ γ i) := by
  obtain ⟨hlτ, hdτ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.teichmullerLiftIsChartLift V n S C τ jτ htp hT
  rw [(hN _ hd).2.2.2.2.2.2.1 _ _ (hS.2 _), untiltNorm_congr_span V hS.1.symm, untiltNorm_prod_coord_pow_of_isLift V hN hdτ hlτ γ hγ0, map_prod]
  simp [map_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormOnBall.supNormOnBall_eq_of_isTeichmullerLift (hN : UntiltNormIsValuation V) (hU : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DistIsSymmetricUltrametric V n S) (hAC : MonicPolynomialsHaveRoots V) {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S}
    {j : S →+* WittVector p O} {τ₀ : Fin n → O} (hl : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀) (hd : IsDistinguished V (j (C.definingEquation p)))
    {τ : S →+* O} {jτ : S →+* WittVector p O} (htp : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTiltPoint V C τ) (hT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTeichmullerLift C τ jτ) (hS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DefinesSamePoint j jτ (C.definingEquation p))
    (N : ℕ) (hN1 : 1 ≤ N) (x : S) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.supNormOnBall V C j (untiltNorm V (j (C.definingEquation p)) (j (monomialPow C N))) x = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.supNormOnBall V C jτ (V.v (∏ i, τ (C.coord i) ^ (N * C.α i))) x := by
  obtain ⟨hlτ, hdτ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.teichmullerLiftIsChartLift V n S C τ jτ htp hT
  have hc : ∀ s, jτ s - j s ∈ Ideal.span {j (C.definingEquation p)} := fun s => by
    have := (Ideal.neg_mem_iff _).2 (hS.2 s); rwa [neg_sub] at this
  have hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V C j jτ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall.isNear_of_sub_mem_span V (fun s => by rw [hS.1]; exact hc s)
  have hd0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j jτ = 0 := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance
    refine le_antisymm (Finset.sup_le fun i _ => ?_) zero_le
    rw [((hN _ hdτ).2.2.2.2.1 _).2 (by rw [hS.1]; exact hc _), zero_div]
  have hrad : untiltNorm V (j (C.definingEquation p)) (j (monomialPow C N)) = V.v (∏ i, τ (C.coord i) ^ (N * C.α i)) :=
    untiltNorm_prod_pow_eq_valuation_of_isTeichmullerLift V hN hd htp hT hS (fun i => N * C.α i)
      (fun i hi => by rw [C.α_zero i hi, mul_zero])
  have hr1 : V.v (∏ i, τ (C.coord i) ^ (N * C.α i)) < 1 := by
    rw [prod_pow_mul_exponent_eq_boundaryMonomialAt_pow, map_pow]; exact pow_lt_one₀ zero_le htp.2 (by omega)
  rw [hrad]
  refine supNormOnBall_congr V (fun c τc hlc hdc => ?_) x
  exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall.mem_ball_iff_of_chartDistance_le V hU hAC hl hlτ hd hdτ hsc (by rw [hd0]; exact zero_le) hr1 hlc hdc).symm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormOnBall
