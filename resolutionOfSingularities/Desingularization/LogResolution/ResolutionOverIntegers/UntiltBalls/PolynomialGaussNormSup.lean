import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ValuationLtOneIdeal

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def valLtOneIdeal (V : PerfectCompleteValuation p O) : Ideal O where
  carrier := {x | V.v x < 1}
  add_mem' {x y} hx hy := lt_of_le_of_lt (V.v.map_add x y) (max_lt hx hy)
  zero_mem' := by simp
  smul_mem' c x hx := by
    show V.v (c * x) < 1
    rw [V.v.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (V.le_one c)) hx

lemma mem_valLtOneIdeal (V : PerfectCompleteValuation p O) (x : O) : x ∈ valLtOneIdeal V ↔ V.v x < 1 := Iff.rfl

lemma v_eq_one_of_not_mem_valLtOneIdeal (V : PerfectCompleteValuation p O) {x : O} (hx : x ∉ valLtOneIdeal V) : V.v x = 1 :=
  le_antisymm (V.le_one x) (not_lt.1 hx)

lemma isMaximal_valLtOneIdeal (V : PerfectCompleteValuation p O) : (valLtOneIdeal V).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨by simp [mem_valLtOneIdeal], fun J x _ hx hxJ => ?_⟩
  obtain ⟨y, hy⟩ := V.dvd_of_le 1 x (by rw [V.v.map_one, v_eq_one_of_not_mem_valLtOneIdeal V hx])
  rw [hy]
  exact J.mul_mem_right y hxJ

instance instIsPrimeValLtOneIdeal (V : PerfectCompleteValuation p O) : (valLtOneIdeal V).IsPrime := (isMaximal_valLtOneIdeal V).isPrime

instance instInfiniteQuotientValLtOneIdeal (V : PerfectCompleteValuation p O) : Infinite (O ⧸ valLtOneIdeal V) := by
  classical
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have := Fintype.ofFinite (O ⧸ valLtOneIdeal V)
  set lift := Function.surjInv (Ideal.Quotient.mk_surjective (I := valLtOneIdeal V))
  obtain ⟨w, hw⟩ := V.res_infinite (Finset.univ.image lift)
  have h1 := hw (lift (Ideal.Quotient.mk (valLtOneIdeal V) w))
    (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have h2 : w - lift (Ideal.Quotient.mk (valLtOneIdeal V) w) ∈ valLtOneIdeal V := by
    rw [← Ideal.Quotient.eq]
    exact (Function.surjInv_eq (Ideal.Quotient.mk_surjective (I := valLtOneIdeal V)) _).symm
  rw [mem_valLtOneIdeal, h1] at h2
  exact lt_irrefl _ h2

lemma exists_v_eval_eq_one_of_coeff_eq_one (V : PerfectCompleteValuation p O) {σ : Type*} (G : MvPolynomial σ O)
    (m0 : σ →₀ ℕ) (h0 : G.coeff m0 = 1) : ∃ ε : σ → O, V.v (MvPolynomial.eval ε G) = 1 := by
  set f := Ideal.Quotient.mk (valLtOneIdeal V)
  have hne : MvPolynomial.map f G ≠ 0 := by
    intro h
    have := congrArg (MvPolynomial.coeff m0) h
    rw [MvPolynomial.coeff_map, h0, map_one, MvPolynomial.coeff_zero_apply] at this
    exact one_ne_zero this
  obtain ⟨x, hx⟩ : ∃ x : σ → O ⧸ valLtOneIdeal V, MvPolynomial.eval x (MvPolynomial.map f G) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (MvPolynomial.funext fun x => by rw [hall x, map_zero])
  set lift := Function.surjInv (Ideal.Quotient.mk_surjective (I := valLtOneIdeal V))
  refine ⟨fun i => lift (x i), v_eq_one_of_not_mem_valLtOneIdeal V ?_⟩
  intro hmem
  apply hx
  have hx' : x = f ∘ (fun i => lift (x i)) := funext fun i => (Function.surjInv_eq _ _).symm
  rw [hx', MvPolynomial.eval_map, ← MvPolynomial.eval₂_comp, Ideal.Quotient.eq_zero_iff_mem]
  exact hmem

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ValuationLtOneIdeal

namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ValuationLtOneIdeal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem polynomialGaussNormLeSup (V : PerfectCompleteValuation p O) (n : ℕ) : PolynomialGaussNormLeSup V n := by
  intro g a ρ hg m
  by_contra hlt
  push Not at hlt
  set w : (Fin n →₀ ℕ) → ℝ≥0 := fun m => V.v (g.coeff m) * V.v ρ ^ (m.sum fun _ k => k)
    with hw
  have hm : m ∈ g.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h0
    rw [h0, map_zero, zero_mul] at hlt
    exact (not_lt.2 zero_le) hlt
  obtain ⟨m0, hm0, hmax⟩ := Finset.exists_max_image g.support w ⟨m, hm⟩
  set c := g.coeff m0 * ρ ^ (m0.sum fun _ k => k) with hc
  have hvc : V.v c = w m0 := by rw [hc, map_mul, map_pow]
  have hdvd : ∀ m', ∃ d, g.coeff m' * ρ ^ (m'.sum fun _ k => k) = c * d := by
    intro m'
    by_cases hs : m' ∈ g.support
    · exact V.dvd_of_le _ c (by rw [hvc, map_mul, map_pow]; exact hmax m' hs)
    · rw [MvPolynomial.notMem_support_iff.1 hs]
      exact ⟨0, by simp⟩
  choose d hd using hdvd
  let d' : (Fin n →₀ ℕ) → O := fun m' => if m' = m0 then 1 else d m'
  have hd' : ∀ m', g.coeff m' * ρ ^ (m'.sum fun _ k => k) = c * d' m' := by
    intro m'
    by_cases h : m' = m0
    · subst h
      simp [d', c]
    · simp only [d', h, if_false]
      exact hd m'
  let G : MvPolynomial (Fin n) O := ∑ m' ∈ g.support, MvPolynomial.monomial m' (d' m')
  have hG0 : G.coeff m0 = 1 := by
    simp only [G, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single m0]
    · simp [d']
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd hm0 h
  obtain ⟨ε, hε⟩ := exists_v_eval_eq_one_of_coeff_eq_one V G m0 hG0
  have heval : MvPolynomial.eval (fun i => ρ * ε i) g = c * MvPolynomial.eval ε G := by
    rw [MvPolynomial.eval_eq']
    simp only [G, map_sum, MvPolynomial.eval_monomial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have := hd' m'
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    rw [← mul_assoc, ← mul_assoc, this]
  have hbd := hg (fun i => ρ * ε i) (fun i => by
    rw [V.v.map_mul]
    exact mul_le_of_le_one_right zero_le (V.le_one _))
  rw [heval, V.v.map_mul, hε, mul_one, hvc] at hbd
  exact absurd (lt_of_lt_of_le hlt (hmax m hm)) (not_lt.2 hbd)

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
