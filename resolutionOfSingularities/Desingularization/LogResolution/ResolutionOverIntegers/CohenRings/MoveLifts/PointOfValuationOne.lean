import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ValuationBoundOfCoefficients
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GaussNormEqSupOpenMoves end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GaussNormEqSupOpenMoves
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormTeichmullerMonomials end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormTeichmullerMonomials
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves
open  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormTeichmullerMonomials  NNReal MvPowerSeries

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.exists_v_eval_eq_one (V : PerfectCompleteValuation p O) {N : ℕ} (G : MvPolynomial (Fin N) O) (d : Fin N →₀ ℕ)
    (hd : V.v (G.coeff d) = 1) : ∃ u : Fin N → O, V.v (MvPolynomial.eval u G) = 1 := by
  have := valLtOneIdeal_isMaximal V
  have : Infinite (O ⧸ valLtOneIdeal V) := infinite_quotient_valLtOneIdeal V
  let q := Ideal.Quotient.mk (valLtOneIdeal V)
  have hne : MvPolynomial.map q G ≠ 0 := by
    intro h
    have := congrArg (MvPolynomial.coeff d) h
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply, Ideal.Quotient.eq_zero_iff_mem, mem_valLtOneIdeal_iff, hd] at this
    exact lt_irrefl _ this
  obtain ⟨x, hx⟩ : ∃ x : Fin N → O ⧸ valLtOneIdeal V, MvPolynomial.eval x (MvPolynomial.map q G) ≠ 0 := by
    by_contra h; push Not at h
    exact hne (MvPolynomial.funext fun x => by rw [h x, map_zero])
  choose u hu using fun i => Ideal.Quotient.mk_surjective (x i)
  refine ⟨u, v_eq_one_of_not_mem_valLtOneIdeal V fun hm => hx ?_⟩
  have hxu : x = fun i => q (u i) := funext fun i => (hu i).symm
  have key : ∀ P : MvPolynomial (Fin N) O,
      MvPolynomial.eval (fun i => q (u i)) (MvPolynomial.map q P) = q (MvPolynomial.eval u P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add P Q hP hQ => simp only [map_add, hP, hQ]
    | mul_X P i h => simp only [map_mul, h, MvPolynomial.map_X, MvPolynomial.eval_X]
  rw [hxu, key G, Ideal.Quotient.eq_zero_iff_mem]; exact hm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.apply_coe_eq_eval {N : ℕ} (a : Fin N → O) (ψ : MvPowerSeries (Fin N) O →+* O)
    (hX : ∀ i, ψ (X i) = a i) (hC : ∀ c, ψ (C c) = c) (P : MvPolynomial (Fin N) O) :
    ψ (P : MvPowerSeries (Fin N) O) = MvPolynomial.eval a P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.coe_C, hC, MvPolynomial.eval_C]
  | add P Q hP hQ => rw [MvPolynomial.coe_add, map_add, map_add, hP, hQ]
  | mul_X P i h => rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, map_mul, h, hX,
      MvPolynomial.eval_X]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.eval_const_mul_monomial {N : ℕ} (ρ : O) (u : Fin N → O) (d : Fin N →₀ ℕ) (c : O) :
    MvPolynomial.eval (fun i => ρ * u i) (MvPolynomial.monomial d c) =
      ρ ^ (∑ i, d i) * MvPolynomial.eval u (MvPolynomial.monomial d c) := by
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, Finsupp.prod_pow, Finsupp.prod_pow]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.exists_radius_lt_one (x t : ℝ) (k : ℕ) (hx0 : 0 ≤ x) (hxt : x < t) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ x < t * r ^ k := by
  have ht : 0 < t := lt_of_le_of_lt hx0 hxt
  set β := x / t with hβ
  have hβ1 : β < 1 := by rw [hβ, div_lt_one ht]; exact hxt
  have hβ0 : 0 ≤ β := div_nonneg hx0 ht.le
  set δ := (1 - β) / (2 * (k + 1)) with hδ
  have hk : (0 : ℝ) < 2 * (k + 1) := by positivity
  have hδ0 : 0 < δ := div_pos (by linarith) hk
  have hδ1 : δ ≤ 1 / 2 := by
    rw [hδ, div_le_iff₀ hk]; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  refine ⟨1 - δ, by linarith, by linarith, ?_⟩
  have hb := one_add_mul_le_pow (a := -δ) (by linarith) k
  have hkδ : (k : ℝ) * δ < 1 - β := by
    rw [hδ, mul_div_assoc', div_lt_iff₀ hk]; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have : β < (1 - δ) ^ k := by
    have e : (1 + -δ) = 1 - δ := by ring
    rw [e] at hb; linarith
  calc x = t * β := by rw [hβ, mul_div_cancel₀ _ ht.ne']
    _ < t * (1 - δ) ^ k := mul_lt_mul_of_pos_left this ht

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves
