import Desingularization.LogResolution.FFiniteResolution.PBasis.NonarchimedeanNewtonMethod.ContractingMapIteration
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
open scoped NNReal
open MvPolynomial

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation

open Desingularization.LogResolution.ThickLocalUniformization

section
variable (p : ℕ) {E : Type*} [Field E] (K0 : Subfield E)
variable {kst : Type*} [Field kst] {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
variable {Jc : Type*} [Fintype Jc] (eI : Jc → α ⊕ β → ℕ) (ex : kst → Jc → kst) (c0 : α → K0) (alK : kst → K0)

noncomputable def truncatedExpansion : ℕ → kst → MvPolynomial β K0
  | 0, c => C (alK c)
  | n + 1, c => ∑ I : Jc,
      (∏ i, (Sum.elim (fun i => C (c0 i)) (fun k => X k) i : MvPolynomial β K0) ^ eI I i) *
        truncatedExpansion n (ex c I) ^ p

def taylorPoint (U : β → E) : α ⊕ β → E := Sum.elim (fun i => (c0 i : E)) U

variable {p K0 eI ex c0 alK}

theorem aeval_truncatedExpansion_zero (U : β → E) (c : kst) : aeval U (truncatedExpansion p K0 eI ex c0 alK 0 c) = (alK c : E) := by
  simp [truncatedExpansion]; rfl

theorem aeval_truncatedExpansion_succ (U : β → E) (n : ℕ) (c : kst) : aeval U (truncatedExpansion p K0 eI ex c0 alK (n + 1) c) =
    ∑ I : Jc, (∏ i, taylorPoint K0 c0 U i ^ eI I i) * aeval U (truncatedExpansion p K0 eI ex c0 alK n (ex c I)) ^ p := by
  simp only [truncatedExpansion, map_sum, map_mul, map_prod, map_pow]
  refine Finset.sum_congr rfl fun I _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  cases i with
  | inl i => simp [taylorPoint]; rfl
  | inr k => simp [taylorPoint]

variable (w : Valuation E ℝ≥0)

theorem valuation_taylorPoint_le_one {U : β → E} (h0 : ∀ i, w (c0 i : E) ≤ 1) (hU : ∀ k, w (U k) ≤ 1) (i : α ⊕ β) :
    w (taylorPoint K0 c0 U i) ≤ 1 := by
  cases i with
  | inl i => exact h0 i
  | inr k => exact hU k

theorem valuation_prod_taylorPoint_pow_le_one {U : β → E} (h0 : ∀ i, w (c0 i : E) ≤ 1) (hU : ∀ k, w (U k) ≤ 1) (I : Jc) :
    w (∏ i, taylorPoint K0 c0 U i ^ eI I i) ≤ 1 := by
  rw [map_prod]
  exact Finset.prod_le_one' fun i _ => by rw [map_pow]; exact pow_le_one' (valuation_taylorPoint_le_one w h0 hU i) _

theorem valuation_aeval_truncatedExpansion_le_one (h1 : ∀ c, w (alK c : E) ≤ 1) (h0 : ∀ i, w (c0 i : E) ≤ 1) {U : β → E} (hU : ∀ k, w (U k) ≤ 1)
    (n : ℕ) (c : kst) : w (aeval U (truncatedExpansion p K0 eI ex c0 alK n c)) ≤ 1 := by
  induction n generalizing c with
  | zero => rw [aeval_truncatedExpansion_zero]; exact h1 c
  | succ n ih =>
    rw [aeval_truncatedExpansion_succ]
    refine Valuation.map_sum_le w fun I _ => ?_
    rw [map_mul, map_pow]
    exact mul_le_one' (valuation_prod_taylorPoint_pow_le_one w h0 hU I) (pow_le_one' (ih _) _)

theorem valuation_prod_taylorPoint_pow_sub_le (h0 : ∀ i, w (c0 i : E) ≤ 1) {U U' : β → E} (hU : ∀ k, w (U k) ≤ 1) (hU' : ∀ k, w (U' k) ≤ 1)
    {d : ℝ≥0} (hd : ∀ k, w (U k - U' k) ≤ d) (I : Jc) :
    w (∏ i, taylorPoint K0 c0 U i ^ eI I i - ∏ i, taylorPoint K0 c0 U' i ^ eI I i) ≤ d := by
  have := valuation_prod_sub_prod_le w Finset.univ (fun i => taylorPoint K0 c0 U i ^ eI I i) (fun i => taylorPoint K0 c0 U' i ^ eI I i)
    (fun _ => 1) d (fun i _ => by rw [map_pow]; exact pow_le_one' (valuation_taylorPoint_le_one w h0 hU i) _)
    (fun i _ => by rw [map_pow]; exact pow_le_one' (valuation_taylorPoint_le_one w h0 hU' i) _) (fun i _ => by
      have h := valuation_pow_sub_pow_le w (taylorPoint K0 c0 U i) (taylorPoint K0 c0 U' i) 1 d (valuation_taylorPoint_le_one w h0 hU i) (valuation_taylorPoint_le_one w h0 hU' i) (by
        cases i with
        | inl i => simp [taylorPoint]
        | inr k => simpa [taylorPoint] using hd k) (eI I i)
      simpa using h)
  simpa using this

theorem valuation_aeval_truncatedExpansion_sub_le (h1 : ∀ c, w (alK c : E) ≤ 1) (h0 : ∀ i, w (c0 i : E) ≤ 1) {U U' : β → E}
    (hU : ∀ k, w (U k) ≤ 1) (hU' : ∀ k, w (U' k) ≤ 1) {d : ℝ≥0} (hd : ∀ k, w (U k - U' k) ≤ d) (n : ℕ) (c : kst) :
    w (aeval U (truncatedExpansion p K0 eI ex c0 alK n c) - aeval U' (truncatedExpansion p K0 eI ex c0 alK n c)) ≤ d := by
  induction n generalizing c with
  | zero => rw [aeval_truncatedExpansion_zero, aeval_truncatedExpansion_zero, sub_self, map_zero]; exact zero_le
  | succ n ih =>
    rw [aeval_truncatedExpansion_succ, aeval_truncatedExpansion_succ, ← Finset.sum_sub_distrib]
    refine Valuation.map_sum_le w fun I _ => ?_
    set a := ∏ i, taylorPoint K0 c0 U i ^ eI I i
    set a' := ∏ i, taylorPoint K0 c0 U' i ^ eI I i
    set b := aeval U (truncatedExpansion p K0 eI ex c0 alK n (ex c I))
    set b' := aeval U' (truncatedExpansion p K0 eI ex c0 alK n (ex c I))
    have e : a * b ^ p - a' * b' ^ p = (a - a') * b ^ p + a' * (b ^ p - b' ^ p) := by ring
    rw [e]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, map_pow]
      calc w (a - a') * w b ^ p ≤ d * 1 :=
            mul_le_mul' (valuation_prod_taylorPoint_pow_sub_le w h0 hU hU' hd I) (pow_le_one' (valuation_aeval_truncatedExpansion_le_one w h1 h0 hU n _) _)
        _ = d := mul_one d
    · rw [map_mul]
      have h2 := valuation_pow_sub_pow_le w b b' 1 d (valuation_aeval_truncatedExpansion_le_one w h1 h0 hU n _) (valuation_aeval_truncatedExpansion_le_one w h1 h0 hU' n _)
        (by simpa using ih (ex c I)) p
      calc w a' * w (b ^ p - b' ^ p) ≤ 1 * d := mul_le_mul' (valuation_prod_taylorPoint_pow_le_one w h0 hU' I) (by simpa using h2)
        _ = d := one_mul d

theorem aeval_truncatedExpansion_mem (S : Subring E) (h1 : ∀ c, (alK c : E) ∈ S) (h0 : ∀ i, (c0 i : E) ∈ S) {U : β → E}
    (hU : ∀ k, U k ∈ S) (n : ℕ) (c : kst) : aeval U (truncatedExpansion p K0 eI ex c0 alK n c) ∈ S := by
  induction n generalizing c with
  | zero => rw [aeval_truncatedExpansion_zero]; exact h1 c
  | succ n ih =>
    rw [aeval_truncatedExpansion_succ]
    refine S.sum_mem fun I _ => S.mul_mem (S.prod_mem fun i _ => S.pow_mem ?_ _) (S.pow_mem (ih _) _)
    cases i with
    | inl i => exact h0 i
    | inr k => exact hU k

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation
