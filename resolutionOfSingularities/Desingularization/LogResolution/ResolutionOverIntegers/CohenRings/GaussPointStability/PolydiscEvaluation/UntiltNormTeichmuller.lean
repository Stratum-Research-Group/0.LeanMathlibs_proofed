import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.ScaledEmbeddingLaurentExpansion
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm
open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding.exists_teichmuller_sub_one_eq_add_p_mul (c : O) : ∃ w : WittVector p O,
    WittVector.teichmuller p c - 1 = WittVector.teichmuller p (c - 1) + (p : WittVector p O) * w := by
  have h := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesTruncation.sub_teichmuller_coeff_zero_mem_span_p (WittVector.teichmuller p c - 1)
  have hc : (WittVector.teichmuller p c - 1).coeff 0 = c - 1 := by
    rw [← WittVector.constantCoeff_apply, map_sub, map_one, WittVector.constantCoeff_apply,
      WittVector.teichmuller_coeff_zero]
  rw [hc] at h
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 h
  exact ⟨w, by rw [mul_comm, hw]; ring⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding.mk_eq_mk_of_sub_mem_span_singleton {ξ x y : WittVector p O} (h : x - y ∈ Ideal.span {ξ}) :
    Ideal.Quotient.mk (Ideal.span {ξ}) x = Ideal.Quotient.mk (Ideal.span {ξ}) y :=
  Ideal.Quotient.eq.2 h

section
variable (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
include hξ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding.untiltNorm_neg (x : WittVector p O) : untiltNorm V ξ (-x) = untiltNorm V ξ x := by
  obtain ⟨-, h2, -, -, -, -, -, -, -, h10, -⟩ := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  rw [show -x = (-1) * x by ring, h2, h10 _ isUnit_one.neg, one_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding.untiltNorm_add_lt_one {a b : WittVector p O} (ha : untiltNorm V ξ a < 1) (hb : untiltNorm V ξ b < 1) :
    untiltNorm V ξ (a + b) < 1 := by
  obtain ⟨-, -, h3, -⟩ := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  exact lt_of_le_of_lt (h3 a b) (max_lt ha hb)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding.untiltNorm_sub_lt_one {a b : WittVector p O} (ha : untiltNorm V ξ a < 1) (hb : untiltNorm V ξ b < 1) :
    untiltNorm V ξ (a - b) < 1 := by
  rw [sub_eq_add_neg]
  exact untiltNorm_add_lt_one V hξ ha (by rwa [untiltNorm_neg V hξ])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding.untiltNorm_one_add_eq_one {x : WittVector p O} (hx : untiltNorm V ξ x < 1) : untiltNorm V ξ (1 + x) = 1 := by
  obtain ⟨-, -, h3, -, -, h6, -, -, -, h10, -⟩ := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  apply le_antisymm (h6 _)
  have h := h3 (1 + x) (-x)
  rw [show 1 + x + -x = 1 by ring, h10 _ isUnit_one, untiltNorm_neg V hξ] at h
  rcases le_max_iff.1 h with h' | h'
  · exact h'
  · exact absurd h' (not_le.2 hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding.untiltNorm_p_mul_lt_one (w : WittVector p O) : untiltNorm V ξ ((p : WittVector p O) * w) < 1 := by
  obtain ⟨-, h2, -, -, -, h6, -, -, -, -, h11⟩ := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  rw [h2]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (h6 w)) h11

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding.untiltNorm_teichmuller_sub_one_lt_one_iff (c : O) :
    untiltNorm V ξ (WittVector.teichmuller p c - 1) < 1 ↔ V.v (c - 1) < 1 := by
  obtain ⟨h1, -⟩ := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  obtain ⟨w, hw⟩ := exists_teichmuller_sub_one_eq_add_p_mul (p := p) c
  constructor
  · intro h
    have h' := untiltNorm_sub_lt_one V hξ h (untiltNorm_p_mul_lt_one V hξ w)
    rwa [hw, add_sub_cancel_right, h1] at h'
  · intro h
    rw [hw]
    exact untiltNorm_add_lt_one V hξ (by rwa [h1]) (untiltNorm_p_mul_lt_one V hξ w)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding.exists_unit_mk_teichmuller_eq_one_add_teichmuller (hac : MonicPolynomialsHaveRoots V) (x : O) (hx : V.v x < 1) : ∃ γ : Oˣ, V.v ((γ : O) - 1) < 1 ∧
    Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p (γ : O)) =
      Ideal.Quotient.mk (Ideal.span {ξ}) (1 + WittVector.teichmuller p x) := by
  obtain ⟨h1, -, -, -, -, -, h7, -⟩ := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  obtain ⟨c, hc⟩ := ChartDistanceProperties.sharpSurjectiveOfAlgClosed V hac ξ hξ (1 + WittVector.teichmuller p x)
  have hn : untiltNorm V ξ (WittVector.teichmuller p c) = 1 := by
    rw [← h7 _ _ hc, untiltNorm_one_add_eq_one V hξ (by rwa [h1])]
  rw [h1] at hn
  have hu : IsUnit c := isUnit_of_dvd_one (V.dvd_of_le 1 c (by rw [hn, map_one]))
  refine ⟨hu.unit, ?_, ?_⟩
  · rw [IsUnit.unit_spec, ← untiltNorm_teichmuller_sub_one_lt_one_iff V hξ]
    have : WittVector.teichmuller p c - 1 - WittVector.teichmuller p x ∈ Ideal.span {ξ} := by
      have := (Ideal.neg_mem_iff _).2 hc
      rwa [show -(1 + WittVector.teichmuller p x - WittVector.teichmuller p c) =
        WittVector.teichmuller p c - 1 - WittVector.teichmuller p x by ring] at this
    rw [h7 _ _ this, h1]
    exact hx
  · rw [IsUnit.unit_spec]
    exact (mk_eq_mk_of_sub_mem_span_singleton hc).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding.exists_mk_teichmuller_eq_one_add_teichmuller (hac : MonicPolynomialsHaveRoots V) (γ : O) (hγ : V.v (γ - 1) < 1) : ∃ x : O, V.v x < 1 ∧
    Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p γ) =
      Ideal.Quotient.mk (Ideal.span {ξ}) (1 + WittVector.teichmuller p x) := by
  obtain ⟨h1, -, -, -, -, -, h7, -⟩ := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  obtain ⟨c, hc⟩ := ChartDistanceProperties.sharpSurjectiveOfAlgClosed V hac ξ hξ (WittVector.teichmuller p γ - 1)
  refine ⟨c, ?_, mk_eq_mk_of_sub_mem_span_singleton (by rwa [show WittVector.teichmuller p γ - (1 + WittVector.teichmuller p c) =
    WittVector.teichmuller p γ - 1 - WittVector.teichmuller p c by ring])⟩
  rw [← h1, ← h7 _ _ hc]
  exact (untiltNorm_teichmuller_sub_one_lt_one_iff V hξ γ).2 hγ
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding
