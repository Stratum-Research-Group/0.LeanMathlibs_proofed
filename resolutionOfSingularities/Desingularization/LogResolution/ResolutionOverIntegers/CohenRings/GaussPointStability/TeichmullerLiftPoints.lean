import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.UntiltRingNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartCorrespondenceTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ElementarySymmetricValuation end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ElementarySymmetricValuation
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupNormOnBall end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupNormOnBall
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormOnBall
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ElementarySymmetricValuation
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall NNReal Polynomial
universe u

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable (V : PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormOnBall.untiltNorm_pow (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x : WittVector p O) (k : ℕ) :
    untiltNorm V ξ (x ^ k) = untiltNorm V ξ x ^ k := by
  rw [← untiltNormMonoidHom_apply V hN hξ, map_pow, untiltNormMonoidHom_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormOnBall.untiltNorm_le_max_sub (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x y : WittVector p O) :
    untiltNorm V ξ x ≤ max (untiltNorm V ξ (x - y)) (untiltNorm V ξ y) := by
  have key := (hN ξ hξ).2.2.1 (x - y) y
  rwa [sub_add_cancel] at key

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormOnBall.supNormOnBall_max_pow_eq_sup_teichmullerLift (hAC : MonicPolynomialsHaveRoots V) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (h : S) (N : ℕ) (hN1 : 1 ≤ N) (m : ℕ) :
    ∃ (s : ℕ) (c : Finset S), ∀ (j : S →+* WittVector p O) (τ₀ : Fin n → O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀ → IsDistinguished V (j (C.definingEquation p)) →
      ∀ (τ' : S →+* O) (jτ' : S →+* WittVector p O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTiltPoint V C τ' → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTeichmullerLift C τ' jτ' → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DefinesSamePoint j jτ' (C.definingEquation p) →
      (max (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.supNormOnBall V C j (untiltNorm V (j (C.definingEquation p)) (j (monomialPow C N))) h)
          (untiltNorm V (j (C.definingEquation p)) (j (∏ i, C.coord i ^ C.α i)) ^ m)) ^ (p ^ s) =
        max (c.sup fun c' => V.v (τ' c')) (untiltNorm V (j (C.definingEquation p)) (j (∏ i, C.coord i ^ C.α i)) ^ (m * p ^ s)) := by
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  obtain ⟨s, c, hc⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltCorrespondence.supBallNormPowEqTiltMaxNorm V n S hAC C h m (fun i => N * C.α i)
    (fun i hi => by
      have hpos := C.α_pos i hi
      exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)))
    (fun i hi => by simp [C.α_zero i hi])
  refine ⟨s, c, fun j τ₀ hl hd τ' jτ' htp hT hS => ?_⟩
  have hx : untiltNorm V (j (C.definingEquation p)) (j (∏ i, C.coord i ^ C.α i)) = V.v (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt C τ') :=
    untiltNorm_prod_pow_eq_valuation_of_isTeichmullerLift V hN hd htp hT hS C.α C.α_zero
  rw [supNormOnBall_eq_of_isTeichmullerLift V hN (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltCorrespondence.distIsSymmetricUltrametric V n S) hAC hl hd htp hT hS N hN1 h, hx]
  exact hc τ' jτ' htp hT

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormOnBall.exists_isTeichmullerLift_definesSamePoint (hAC : MonicPolynomialsHaveRoots V) {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {j : S →+* WittVector p O} {τ₀ : Fin n → O}
    (hl : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀) (hd : IsDistinguished V (j (C.definingEquation p))) :
    ∃ (τ : S →+* O) (jτ : S →+* WittVector p O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTiltPoint V C τ ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTeichmullerLift C τ jτ ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DefinesSamePoint j jτ (C.definingEquation p) := by
  choose σ hσ using fun i => Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.sharpSurjectiveOfAlgClosed V hAC (j (C.definingEquation p)) hd (j (C.coord i))
  obtain ⟨τ, -, hcorr, hsame⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltCorrespondence.everyPointCorrespondsToTilt V n S hAC C j τ₀ σ hl hd hσ
  obtain ⟨jτ, hjτ, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsUniqueTeichmullerLift (p := p) (O := O) n S C τ
  exact ⟨τ, jτ, hcorr.1, hjτ, hsame jτ hjτ⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormOnBall
