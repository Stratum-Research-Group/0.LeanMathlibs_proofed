import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TeichmullerLiftSupNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ElementarySymmetricValuation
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

variable (V : PerfectCompleteValuation p O)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormOnBall.untiltRingNorm (ξ : WittVector p O) (z : UntiltRing V ξ) : ℝ≥0 :=
  untiltNorm V ξ (Function.surjInv (Ideal.Quotient.mk_surjective (I := Ideal.span {ξ})) z)

variable {V}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormOnBall.untiltRingNorm_mk (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x : WittVector p O) :
    untiltRingNorm V ξ (Ideal.Quotient.mk _ x) = untiltNorm V ξ x := by
  unfold untiltRingNorm
  apply (hN ξ hξ).2.2.2.2.2.2.1
  exact Ideal.Quotient.eq.1 (Function.surjInv_eq (Ideal.Quotient.mk_surjective (I := Ideal.span {ξ})) _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormOnBall.untiltNorm_one (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) : untiltNorm V ξ 1 = 1 :=
  (hN ξ hξ).2.2.2.2.2.2.2.2.2.1 1 isUnit_one

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormOnBall.untiltNorm_neg (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x : WittVector p O) :
    untiltNorm V ξ (-x) = untiltNorm V ξ x := by
  rw [show -x = (-1) * x by ring, (hN ξ hξ).2.1, (hN ξ hξ).2.2.2.2.2.2.2.2.2.1 (-1) isUnit_one.neg, one_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormOnBall.untiltRingNorm_isMultiplicativeUltrametric (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) :
    (∀ x y, untiltRingNorm V ξ (x * y) = untiltRingNorm V ξ x * untiltRingNorm V ξ y) ∧ (∀ x y, untiltRingNorm V ξ (x + y) ≤ max (untiltRingNorm V ξ x) (untiltRingNorm V ξ y)) ∧
    (∀ x, untiltRingNorm V ξ (-x) = untiltRingNorm V ξ x) ∧ untiltRingNorm V ξ 0 = 0 ∧ untiltRingNorm V ξ 1 = 1 := by
  have hs := Ideal.Quotient.mk_surjective (I := Ideal.span {ξ})
  refine ⟨fun z w => ?_, fun z w => ?_, fun z => ?_, ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := hs z
    obtain ⟨y, rfl⟩ := hs w
    rw [← map_mul, untiltRingNorm_mk hN hξ, untiltRingNorm_mk hN hξ, untiltRingNorm_mk hN hξ, (hN ξ hξ).2.1]
  · obtain ⟨x, rfl⟩ := hs z
    obtain ⟨y, rfl⟩ := hs w
    rw [← map_add, untiltRingNorm_mk hN hξ, untiltRingNorm_mk hN hξ, untiltRingNorm_mk hN hξ]
    exact (hN ξ hξ).2.2.1 _ _
  · obtain ⟨x, rfl⟩ := hs z
    rw [← map_neg, untiltRingNorm_mk hN hξ, untiltRingNorm_mk hN hξ, untiltNorm_neg hN hξ]
  · rw [← map_zero (Ideal.Quotient.mk (Ideal.span {ξ})), untiltRingNorm_mk hN hξ]
    exact ((hN ξ hξ).2.2.2.2.1 0).2 (Ideal.zero_mem _)
  · rw [← map_one (Ideal.Quotient.mk (Ideal.span {ξ})), untiltRingNorm_mk hN hξ, untiltNorm_one hN hξ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormOnBall.sup_untiltNorm_roots_pow_eq_sup_coeff_pow (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {D : ℕ} (hD : 1 ≤ D)
    (b lam : Fin D → WittVector p O)
    (hpoly : (X ^ D + ∑ i : Fin D, C (Ideal.Quotient.mk (Ideal.span {ξ}) (b i)) * X ^ (D - 1 - (i : ℕ)) :
      (UntiltRing V ξ)[X]) = ∏ k : Fin D, (X - C (Ideal.Quotient.mk (Ideal.span {ξ}) (lam k))))
    (L : ℕ) (hL0 : 0 < L) (hL : ∀ i : Fin D, ((i : ℕ) + 1) ∣ L) :
    (Finset.univ.sup fun k => untiltNorm V ξ (lam k)) ^ L =
      Finset.univ.sup fun i : Fin D => untiltNorm V ξ (b i) ^ (L / ((i : ℕ) + 1)) := by
  obtain ⟨hmul, hadd, hneg, h0, h1⟩ := untiltRingNorm_isMultiplicativeUltrametric hN hξ
  have key := sup_v_pow_eq_sup_v_esymm_pow (untiltRingNorm V ξ) hmul hadd hneg h0 h1 hD (fun k => Ideal.Quotient.mk _ (lam k)) L hL0 hL
  simp only [untiltRingNorm_mk hN hξ] at key
  rw [key]
  refine Finset.sup_congr rfl fun i _ => ?_
  rw [← untiltRingNorm_mk hN hξ (b i), coeff_eq_neg_one_pow_mul_esymm _ _ hpoly i, hmul, v_pow (untiltRingNorm V ξ) hmul h1, hneg, h1, one_pow, one_mul]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormOnBall
