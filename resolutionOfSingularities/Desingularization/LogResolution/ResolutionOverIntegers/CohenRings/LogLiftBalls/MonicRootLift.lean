import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltRingNorm
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRingRootExistence end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRingRootExistence

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltRingAlgClosed
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 

open Polynomial NNReal Finset

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltRingAlgClosed.exists_isUnit_root_mod_of_coeff_norm_eq_one (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) (hQ : QuotSpanEquivUntiltQuot V) (hAC : MonicPolynomialsHaveRoots V)
    {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (ϖ : O)
    (hϖ : untiltNorm V ξ (p : WittVector p O) ≤ V.v ϖ) (hϖ1 : V.v ϖ < 1)
    (d : ℕ) (w : ℕ → UntiltRing V ξ) (hwd : w d = 1) (j : ℕ) (hj : j < d) (hwj : untiltRingNorm V ξ (w j) = 1) :
    ∃ β : UntiltRing V ξ, IsUnit β ∧ ∃ z,
      ∑ i ∈ range (d + 1), w i * β ^ i =
        Ideal.Quotient.mk _ (WittVector.teichmuller p ϖ) * z := by
  have : Nontrivial O := ⟨⟨0, 1, fun h => by have := congrArg V.v h; simp at this⟩⟩
  set T := Ideal.span ({WittVector.teichmuller p ϖ, ξ} : Set (WittVector p O)) with hT
  obtain ⟨e, he⟩ := hQ ξ ϖ hξ hϖ
  have hle : Ideal.span {ξ} ≤ T := Ideal.span_mono (by simp)
  set π := Ideal.Quotient.factor hle with hπ
  set ρ : O →+* WittVector p O ⧸ T := e.toRingHom.comp (Ideal.Quotient.mk _) with hρdef
  have hρ : ∀ b, ρ b = Ideal.Quotient.mk T (WittVector.teichmuller p b) := fun b => he b
  have ht : ∀ i, ∃ t : O, ρ t = π (w i) := fun i => by
    obtain ⟨q, hq⟩ := e.surjective (π (w i))
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨t, hq⟩
  choose t ht using ht
  set G : O[X] := X ^ d + ∑ i : Fin d, C (t i) * X ^ (i : ℕ) with hG
  have hdeg : degree (∑ i : Fin d, C (t i) * X ^ (i : ℕ)) < d := degree_sum_fin_lt _
  have hmon : G.Monic := monic_X_pow_add hdeg
  have hnd : G.natDegree = d := by
    rw [hG, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  have hcj : G.coeff j = t j := by
    rw [hG, coeff_add, coeff_X_pow, if_neg (by omega), zero_add, finsetSum_coeff,
      Finset.sum_eq_single (⟨j, hj⟩ : Fin d)]
    · simp
    · intro b _ hb
      rw [coeff_C_mul_X_pow, if_neg]
      intro h; exact hb (Fin.ext h.symm)
    · simp
  have hvt : V.v (t j) = 1 := by
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (w j)
    have h1 : untiltNorm V ξ x = 1 := by rw [← untiltRingNorm_mk V hN hξ, hx, hwj]
    have h2 : x - WittVector.teichmuller p (t j) ∈ T := by
      rw [← Ideal.Quotient.eq, ← hρ, ht, ← hx, hπ, Ideal.Quotient.factor_mk]
    have h3 : untiltNorm V ξ (x - WittVector.teichmuller p (t j)) ≤ V.v ϖ :=
      ((hN ξ hξ).2.2.2.1 _ _).2 h2
    have h4 : untiltNorm V ξ x ≤ max (untiltNorm V ξ (x - WittVector.teichmuller p (t j)))
        (untiltNorm V ξ (WittVector.teichmuller p (t j))) := by
      have := (hN ξ hξ).2.2.1 (x - WittVector.teichmuller p (t j)) (WittVector.teichmuller p (t j))
      rwa [sub_add_cancel] at this
    rw [(hN ξ hξ).1, h1] at h4
    refine le_antisymm (V.le_one _) ?_
    rcases le_max_iff.1 h4 with h | h
    · exact absurd (h.trans h3) (not_le.2 hϖ1)
    · exact h
  obtain ⟨b, hb, hvb⟩ := exists_root_valuation_eq_one_of_monic V hAC d G hmon hnd j hj (by rw [hcj, hvt])
  set β : UntiltRing V ξ := Ideal.Quotient.mk _ (WittVector.teichmuller p b) with hβ
  have hβu : IsUnit β := isUnit_of_untiltRingNorm_eq_one V hN hξ β (by rw [hβ, untiltRingNorm_mk_teichmuller V hN hξ, hvb])
  refine ⟨β, hβu, ?_⟩
  have hπβ : π β = ρ b := by rw [hβ, hπ, Ideal.Quotient.factor_mk, hρ]
  have hS : π (∑ i ∈ range (d + 1), w i * β ^ i) = 0 := by
    rw [map_sum, sum_range_succ]
    simp only [map_mul, map_pow, hπβ, ← ht]
    rw [ht d, hwd, map_one, one_mul]
    have h0 : ρ (G.eval b) = 0 := by rw [hb, map_zero]
    rw [hG, eval_add, eval_pow, eval_X, eval_finsetSum, map_add, map_pow, map_sum] at h0
    rw [← h0, add_comm, ← Fin.sum_univ_eq_sum_range (fun i => ρ (t i) * ρ b ^ i) d]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (∑ i ∈ range (d + 1), w i * β ^ i)
  rw [← hs, hπ, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem, hT,
    Ideal.mem_span_pair] at hS
  obtain ⟨r1, r2, hr⟩ := hS
  refine ⟨Ideal.Quotient.mk _ r1, ?_⟩
  rw [← hs, ← hr, map_add, map_mul, map_mul, mul_comm (Ideal.Quotient.mk _ r1)]
  have : (Ideal.Quotient.mk (Ideal.span {ξ})) ξ = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self ξ)
  rw [this, mul_zero, add_zero]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltRingAlgClosed
