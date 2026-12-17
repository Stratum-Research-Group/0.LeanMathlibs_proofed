import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.BallSupNormTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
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

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.TeichmullerSupNorm.exists_supNormOnBall_pow_eq_finset_sup (hAC : MonicPolynomialsHaveRoots V) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (h : S) (γ : Fin n → ℕ)
    (hγ1 : ∀ i ∈ C.xs, 1 ≤ γ i) (hγ0 : ∀ i ∉ C.xs, γ i = 0) (m : ℕ) :
    ∃ (d : ℕ) (T : Finset S), 0 < d ∧ ∀ (j : S →+* WittVector p O) (τ₀ : Fin n → O),
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ₀ → IsDistinguished V (j (C.definingEquation p)) →
      (max (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.supNormOnBall V C j (untiltNorm V (j (C.definingEquation p)) (j (∏ i, C.coord i ^ γ i))) h)
          (untiltNorm V (j (C.definingEquation p)) (j (∏ i, C.coord i ^ C.α i)) ^ m)) ^ d =
        T.sup fun t => untiltNorm V (j (C.definingEquation p)) (j t) := by
  classical
  have hN := ChartDistanceProperties.untiltNormIsValuation V
  obtain ⟨s, c, hball⟩ := exists_supNormOnBall_pow_eq_teichmuller V hAC C h γ hγ1 hγ0 m
  choose Dd ad hD1 hdn using fun c' : S => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltCorrespondence.existsSplitPolynomialApproximatingTilts_of_monicPolynomialsHaveRoots V hAC n S hAC C c' (m * p ^ s)
  set L : ℕ := ∏ c' ∈ c, (Dd c').factorial with hLdef
  have hL0 : 0 < L := Finset.prod_pos fun _ _ => Nat.factorial_pos _
  have hLdiv : ∀ c' ∈ c, ∀ i : Fin (Dd c'), ((i : ℕ) + 1) ∣ L := fun c' hc' i =>
    (Nat.dvd_factorial (by omega) (by omega : (i : ℕ) + 1 ≤ Dd c')).trans (Finset.dvd_prod_of_mem _ hc')
  set t0 : S := (∏ i, C.coord i ^ C.α i) ^ (m * p ^ s * L) with ht0
  refine ⟨p ^ s * L, c.biUnion (fun c' => Finset.univ.image fun i : Fin (Dd c') => ad c' i ^ (L / ((i : ℕ) + 1))) ∪
    {t0}, Nat.mul_pos (pow_pos hp.out.pos _) hL0, fun j τ₀ hl hd => ?_⟩
  set ξ := j (C.definingEquation p) with hξ
  set E := untiltNorm V ξ (j (∏ i, C.coord i ^ C.α i)) with hEdef
  set G := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.supNormOnBall V C j (untiltNorm V ξ (j (∏ i, C.coord i ^ γ i))) h with hG
  have hE : E = V.v (∏ i, τ₀ i ^ C.α i) := untiltNorm_prod_coord_pow_exponent_of_isLift V hN hd hl
  have hH := hball j τ₀ hl hd
  obtain ⟨τ0, jτ0, htp0, hT0, hS0⟩ := exists_isTeichmullerLift_definesSamePoint V hAC hl hd
  choose lam hpoly hP1 hP2 using fun c' => hdn c' j τ₀ hl hd
  set M : S → ℝ≥0 := fun c' => Finset.univ.sup fun k => untiltNorm V ξ (lam c' k) with hM
  set E' := E ^ (m * p ^ s) with hE'
  have hK : max (c.sup M) E' = (max G (E ^ m)) ^ (p ^ s) := by
    apply le_antisymm
    · refine max_le (Finset.sup_le fun c' hc' => Finset.sup_le fun k _ => ?_) ?_
      · obtain ⟨τ', jτ', htp, hT, hS, hk⟩ := hP1 c' k
        rw [hH τ' jτ' htp hT hS]
        refine (untiltNorm_le_max_sub V hN hd _ (WittVector.teichmuller p (τ' c'))).trans (max_le ?_ ?_)
        · rw [← hE] at hk; exact hk.trans (le_max_right _ _)
        · rw [(hN _ hd).1]; exact (Finset.le_sup (f := fun c' => V.v (τ' c')) hc').trans (le_max_left _ _)
      · rw [hH τ0 jτ0 htp0 hT0 hS0]; exact le_max_right _ _
    · rw [hH τ0 jτ0 htp0 hT0 hS0]
      refine max_le (Finset.sup_le fun c' hc' => ?_) (le_max_right _ _)
      obtain ⟨k, hk⟩ := hP2 c' τ0 jτ0 htp0 hT0 hS0
      rw [← (hN _ hd).1]
      refine (untiltNorm_le_max_sub V hN hd _ (lam c' k)).trans (max_le ?_ ?_)
      · have hk' : untiltNorm V ξ (WittVector.teichmuller p (τ0 c') - lam c' k) ≤ E' := by
          rw [← untiltNorm_neg hN hd, neg_sub, hE', hE]; exact hk
        exact hk'.trans (le_max_right _ _)
      · exact (Finset.le_sup (f := fun k => untiltNorm V ξ (lam c' k)) (Finset.mem_univ k)).trans
          ((Finset.le_sup (f := M) hc').trans (le_max_left _ _))
  have hNewt : ∀ c' ∈ c, M c' ^ L = Finset.univ.sup fun i : Fin (Dd c') =>
      untiltNorm V ξ (j (ad c' i)) ^ (L / ((i : ℕ) + 1)) := fun c' hc' =>
    sup_untiltNorm_roots_pow_eq_sup_coeff_pow hN hd (hD1 c') (fun i => j (ad c' i)) (lam c') (hpoly c') L hL0 (hLdiv c' hc')
  rw [pow_mul, ← hK, max_pow, sup_pow c M (by omega)]
  have ht0v : untiltNorm V ξ (j t0) = E' ^ L := by
    rw [ht0, map_pow, untiltNorm_pow V hN hd, hE', ← pow_mul]
  apply le_antisymm
  · refine max_le (Finset.sup_le fun c' hc' => ?_) ?_
    · rw [hNewt c' hc']
      refine Finset.sup_le fun i _ => ?_
      rw [← untiltNorm_pow V hN hd, ← map_pow]
      exact Finset.le_sup (f := fun t => untiltNorm V ξ (j t)) (Finset.mem_union_left _
        (Finset.mem_biUnion.2 ⟨c', hc', Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩))
    · rw [← ht0v]
      exact Finset.le_sup (f := fun t => untiltNorm V ξ (j t)) (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  · refine Finset.sup_le fun t ht => ?_
    rcases Finset.mem_union.1 ht with ht | ht
    · obtain ⟨c', hc', ht⟩ := Finset.mem_biUnion.1 ht
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
      rw [map_pow, untiltNorm_pow V hN hd]
      refine le_trans ?_ (le_max_left _ _)
      refine le_trans ?_ (Finset.le_sup (f := fun c' => M c' ^ L) hc')
      rw [hNewt c' hc']
      exact Finset.le_sup (f := fun i : Fin (Dd c') => untiltNorm V ξ (j (ad c' i)) ^ (L / ((i : ℕ) + 1)))
        (Finset.mem_univ i)
    · rw [Finset.mem_singleton.1 ht, ht0v]; exact le_max_right _ _

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.TeichmullerSupNorm
