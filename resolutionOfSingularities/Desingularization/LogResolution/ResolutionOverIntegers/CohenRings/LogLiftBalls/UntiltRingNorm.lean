import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.VanishingOnBall
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.AdicCompletion.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRingRootExistence end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRingRootExistence

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltRingAlgClosed
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 

open Polynomial NNReal Finset

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltRingAlgClosed.exists_root_valuation_eq_one_of_monic (V : PerfectCompleteValuation p O) (hAC : MonicPolynomialsHaveRoots V) :
    ∀ (d : ℕ) (G : O[X]), G.Monic → G.natDegree = d → ∀ j < d, V.v (G.coeff j) = 1 →
      ∃ b, G.eval b = 0 ∧ V.v b = 1 := by
  intro d
  induction d with
  | zero => intro G _ _ j hj; omega
  | succ d ih =>
    intro G hG hd j hj hGj
    have : Nontrivial O := ⟨⟨0, 1, fun h => by have := congrArg V.v h; simp at this⟩⟩
    obtain ⟨b, hb⟩ := hAC G hG (by omega)
    by_cases hb1 : V.v b = 1
    · exact ⟨b, hb, hb1⟩
    have hb1' : V.v b < 1 := lt_of_le_of_ne (V.le_one b) hb1
    set G1 := G /ₘ (X - C b) with hG1
    have hmul : G1 * (X - C b) = G := by
      rw [mul_comm]; exact mul_divByMonic_eq_iff_isRoot.2 hb
    have hG1m : G1.Monic := by
      refine Monic.of_mul_monic_left (monic_X_sub_C b) ?_
      rw [mul_comm, hmul]; exact hG
    have hG1d : G1.natDegree = d := by
      rw [hG1, natDegree_divByMonic _ (monic_X_sub_C b), natDegree_X_sub_C, hd]; rfl
    cases j with
    | zero =>
      exfalso
      have h0 : G.coeff 0 = G1.coeff 0 * (-b) := by
        rw [← hmul, mul_coeff_zero]; simp
      have : V.v (G.coeff 0) ≤ V.v b := by
        rw [h0, map_mul, Valuation.map_neg]
        calc V.v (G1.coeff 0) * V.v b ≤ 1 * V.v b := by gcongr; exact V.le_one _
          _ = V.v b := one_mul _
      rw [hGj] at this
      exact absurd this (not_le.2 hb1')
    | succ i =>
      have hi : G.coeff (i + 1) = G1.coeff i - G1.coeff (i + 1) * b := by
        rw [← hmul, coeff_mul_X_sub_C]
      have hlt : V.v (G1.coeff (i + 1) * b) < V.v (G.coeff (i + 1)) := by
        rw [hGj, map_mul]
        calc V.v (G1.coeff (i + 1)) * V.v b ≤ 1 * V.v b := by gcongr; exact V.le_one _
          _ < 1 := by rwa [one_mul]
      have e : G1.coeff i = G.coeff (i + 1) + G1.coeff (i + 1) * b := by rw [hi]; ring
      have hv : V.v (G1.coeff i) = 1 := by
        rw [e, Valuation.map_add_eq_of_lt_left _ hlt, hGj]
      obtain ⟨b', hb', hb'1⟩ := ih G1 hG1m hG1d i (by omega) hv
      refine ⟨b', ?_, hb'1⟩
      rw [← hmul, eval_mul, hb', zero_mul]

section

variable (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
include hN hξ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltRingAlgClosed.untiltRingNorm_mk (x : WittVector p O) : untiltRingNorm V ξ (Ideal.Quotient.mk _ x) = untiltNorm V ξ x := by
  unfold untiltRingNorm
  refine (hN ξ hξ).2.2.2.2.2.2.1 _ _ ?_
  rw [← Ideal.Quotient.eq]
  exact Function.surjInv_eq Ideal.Quotient.mk_surjective _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltRingAlgClosed.untiltRingNorm_mul (x y : UntiltRing V ξ) : untiltRingNorm V ξ (x * y) = untiltRingNorm V ξ x * untiltRingNorm V ξ y := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, untiltRingNorm_mk V hN hξ, untiltRingNorm_mk V hN hξ, untiltRingNorm_mk V hN hξ]
  exact (hN ξ hξ).2.1 a b

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltRingAlgClosed.untiltRingNorm_add_le (x y : UntiltRing V ξ) : untiltRingNorm V ξ (x + y) ≤ max (untiltRingNorm V ξ x) (untiltRingNorm V ξ y) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_add, untiltRingNorm_mk V hN hξ, untiltRingNorm_mk V hN hξ, untiltRingNorm_mk V hN hξ]
  exact (hN ξ hξ).2.2.1 a b

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltRingAlgClosed.untiltRingNorm_eq_zero_iff (x : UntiltRing V ξ) : untiltRingNorm V ξ x = 0 ↔ x = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [untiltRingNorm_mk V hN hξ, Ideal.Quotient.eq_zero_iff_mem]
  exact (hN ξ hξ).2.2.2.2.1 a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltRingAlgClosed.untiltRingNorm_le_one (x : UntiltRing V ξ) : untiltRingNorm V ξ x ≤ 1 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [untiltRingNorm_mk V hN hξ]; exact (hN ξ hξ).2.2.2.2.2.1 a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltRingAlgClosed.untiltRingNorm_mk_teichmuller (c : O) :
    untiltRingNorm V ξ (Ideal.Quotient.mk _ (WittVector.teichmuller p c)) = V.v c := by
  rw [untiltRingNorm_mk V hN hξ]; exact (hN ξ hξ).1 c

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltRingAlgClosed.untiltRingNorm_one : untiltRingNorm V ξ 1 = 1 := by
  rw [← map_one (Ideal.Quotient.mk (Ideal.span {ξ})), ← map_one (WittVector.teichmuller p),
    untiltRingNorm_mk_teichmuller V hN hξ, map_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltRingAlgClosed.exists_eq_mul_of_untiltRingNorm_le (x y : UntiltRing V ξ) (h : untiltRingNorm V ξ x ≤ untiltRingNorm V ξ y) : ∃ z, x = y * z := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [untiltRingNorm_mk V hN hξ, untiltRingNorm_mk V hN hξ] at h
  obtain ⟨z, hz⟩ := (hN ξ hξ).2.2.2.2.2.2.2.1 a b h
  refine ⟨Ideal.Quotient.mk _ z, ?_⟩
  rw [← map_mul]; exact Ideal.Quotient.eq.2 hz

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltRingAlgClosed.untiltRingNorm_neg (x : UntiltRing V ξ) : untiltRingNorm V ξ (-x) = untiltRingNorm V ξ x := by
  have h1 : untiltRingNorm V ξ (-1) = 1 := by
    have e : untiltRingNorm V ξ (-1) * untiltRingNorm V ξ (-1) = 1 := by
      rw [← untiltRingNorm_mul V hN hξ, neg_one_mul, neg_neg, untiltRingNorm_one V hN hξ]
    have hle := untiltRingNorm_le_one V hN hξ (-1)
    by_contra hne
    have hlt : untiltRingNorm V ξ (-1) < 1 := lt_of_le_of_ne hle hne
    have : untiltRingNorm V ξ (-1) * untiltRingNorm V ξ (-1) < 1 :=
      calc untiltRingNorm V ξ (-1) * untiltRingNorm V ξ (-1) ≤ 1 * untiltRingNorm V ξ (-1) := by gcongr
        _ < 1 := by rwa [one_mul]
    rw [e] at this; exact lt_irrefl _ this
  rw [neg_eq_neg_one_mul, untiltRingNorm_mul V hN hξ, h1, one_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltRingAlgClosed.untiltRingNorm_sub_le (x y : UntiltRing V ξ) : untiltRingNorm V ξ (x - y) ≤ max (untiltRingNorm V ξ x) (untiltRingNorm V ξ y) := by
  rw [sub_eq_add_neg, ← untiltRingNorm_neg V hN hξ y]; exact untiltRingNorm_add_le V hN hξ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltRingAlgClosed.isUnit_of_untiltRingNorm_eq_one (x : UntiltRing V ξ) (h : untiltRingNorm V ξ x = 1) : IsUnit x := by
  obtain ⟨z, hz⟩ := exists_eq_mul_of_untiltRingNorm_le V hN hξ 1 x (by rw [h, untiltRingNorm_one V hN hξ])
  exact IsUnit.of_mul_eq_one z hz.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltRingAlgClosed.untiltRingNorm_pow (x : UntiltRing V ξ) (k : ℕ) : untiltRingNorm V ξ (x ^ k) = untiltRingNorm V ξ x ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, untiltRingNorm_one V hN hξ]
  | succ k ih => rw [pow_succ, untiltRingNorm_mul V hN hξ, ih, pow_succ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltRingAlgClosed.nontrivial_untiltRing : Nontrivial (UntiltRing V ξ) :=
  ⟨⟨0, 1, fun h => by
    have := untiltRingNorm_one V hN hξ
    rw [← h, (untiltRingNorm_eq_zero_iff V hN hξ 0).2 rfl] at this
    exact zero_ne_one this⟩⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltRingAlgClosed
