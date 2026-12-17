import Desingularization.LogResolution.FFiniteResolution.PBasis.NonarchimedeanNewtonMethod.TruncatedExpansion
open scoped NNReal
open MvPolynomial

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation

open Desingularization.LogResolution.ThickLocalUniformization

section
variable (p : ℕ) {E : Type*} [Field E] (K0 : Subfield E)
variable {kst : Type*} [Field kst] {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
variable {Jc : Type*} [Fintype Jc] (eI : Jc → α ⊕ β → ℕ) (ex : kst → Jc → kst) (c0 : α → K0) (alK : kst → K0)
variable {γ J : Type*} [Fintype γ] [DecidableEq γ] [Fintype J]
variable (P : γ ⊕ β → J → MvPolynomial γ kst) (T : J → K0)

noncomputable def expandedPolynomial (n : ℕ) (j : γ ⊕ β) (I : J) : MvPolynomial (γ ⊕ β) K0 :=
  ∑ m ∈ (P j I).support, rename Sum.inr (truncatedExpansion p K0 eI ex c0 alK n ((P j I).coeff m)) *
    rename Sum.inl (monomial m (1 : K0))

noncomputable def systemRightSide (n : ℕ) (j : γ ⊕ β) : MvPolynomial (γ ⊕ β) K0 :=
  ∑ I, C (T I) * expandedPolynomial p K0 eI ex c0 alK P n j I ^ p

variable {p K0 eI ex c0 alK P T}

theorem aeval_expandedPolynomial (V : γ ⊕ β → E) (n : ℕ) (j : γ ⊕ β) (I : J) :
    aeval V (expandedPolynomial p K0 eI ex c0 alK P n j I) = ∑ m ∈ (P j I).support,
      aeval (fun k => V (Sum.inr k)) (truncatedExpansion p K0 eI ex c0 alK n ((P j I).coeff m)) *
        ∏ i ∈ m.support, V (Sum.inl i) ^ m i := by
  simp only [expandedPolynomial, map_sum, map_mul, aeval_rename, aeval_monomial, map_one, one_mul, Finsupp.prod]
  rfl

theorem aeval_systemRightSide (V : γ ⊕ β → E) (n : ℕ) (j : γ ⊕ β) :
    aeval V (systemRightSide p K0 eI ex c0 alK P T n j) = ∑ I, (T I : E) * aeval V (expandedPolynomial p K0 eI ex c0 alK P n j I) ^ p := by
  simp only [systemRightSide, map_sum, map_mul, map_pow, aeval_C]
  rfl

theorem pderiv_systemRightSide [CharP E p] (n : ℕ) (j k : γ ⊕ β) : pderiv k (systemRightSide p K0 eI ex c0 alK P T n j) = 0 := by
  have hp0 : (p : MvPolynomial (γ ⊕ β) K0) = 0 := by
    have h : (p : K0) = 0 := by
      apply Subtype.ext
      simp [CharP.cast_eq_zero E p]
    rw [← map_natCast (C : K0 →+* MvPolynomial (γ ⊕ β) K0), h, map_zero]
  simp only [systemRightSide, map_sum]
  refine Finset.sum_eq_zero fun I _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, pderiv_C, smul_zero, add_zero, nsmul_eq_mul, hp0, zero_mul,
    smul_zero]

theorem aeval_systemRightSide_mem (S : Subring E) (hT : ∀ I, (T I : E) ∈ S) (h1 : ∀ c, (alK c : E) ∈ S)
    (h0 : ∀ i, (c0 i : E) ∈ S) {V : γ ⊕ β → E} (hV : ∀ l, V l ∈ S) (n : ℕ) (j : γ ⊕ β) :
    aeval V (systemRightSide p K0 eI ex c0 alK P T n j) ∈ S := by
  rw [aeval_systemRightSide]
  refine S.sum_mem fun I _ => S.mul_mem (hT I) (S.pow_mem ?_ _)
  rw [aeval_expandedPolynomial]
  exact S.sum_mem fun m _ => S.mul_mem (aeval_truncatedExpansion_mem S h1 h0 (fun k => hV _) n _)
    (S.prod_mem fun i _ => S.pow_mem (hV _) _)

variable (w : Valuation E ℝ≥0)

theorem valuation_prod_pow_le_of_sum_le {V : γ ⊕ β → E} {B : ℝ≥0} (hB : 1 ≤ B) (hV : ∀ i, w (V (Sum.inl i)) ≤ B) {Dm : ℕ} (m : γ →₀ ℕ)
    (hm : ∑ i ∈ m.support, m i ≤ Dm) : w (∏ i ∈ m.support, V (Sum.inl i) ^ m i) ≤ B ^ Dm := by
  refine (valuation_prod_le w m.support _ (fun i => B ^ m i) fun i _ => by rw [map_pow]; exact pow_le_pow_left' (hV i) _).trans ?_
  rw [Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_right₀ hB hm

theorem valuation_prod_pow_sub_prod_pow_le {V V' : γ ⊕ β → E} {B d : ℝ≥0} (hB : 1 ≤ B) (hV : ∀ i, w (V (Sum.inl i)) ≤ B)
    (hV' : ∀ i, w (V' (Sum.inl i)) ≤ B) (hd : ∀ l, w (V l - V' l) ≤ d) {Dm : ℕ} (m : γ →₀ ℕ)
    (hm : ∑ i ∈ m.support, m i ≤ Dm) :
    w (∏ i ∈ m.support, V (Sum.inl i) ^ m i - ∏ i ∈ m.support, V' (Sum.inl i) ^ m i) ≤ B ^ Dm * d := by
  refine (valuation_prod_sub_prod_le w m.support _ _ (fun i => B ^ m i) d (fun i _ => by rw [map_pow]; exact pow_le_pow_left' (hV i) _)
    (fun i _ => by rw [map_pow]; exact pow_le_pow_left' (hV' i) _) (fun i _ => valuation_pow_sub_pow_le w _ _ B d (hV i) (hV' i)
      ((hd _).trans (le_mul_of_one_le_left zero_le hB)) _)).trans ?_
  rw [Finset.prod_pow_eq_pow_sum]
  exact mul_le_mul' (pow_le_pow_right₀ hB hm) le_rfl

variable (Dm : ℕ) (hdeg : ∀ j I, ∀ m ∈ (P j I).support, ∑ i ∈ m.support, m i ≤ Dm)
include hdeg

theorem valuation_aeval_expandedPolynomial_sub_le (h1 : ∀ c, w (alK c : E) ≤ 1) (h0 : ∀ i, w (c0 i : E) ≤ 1) {V V' : γ ⊕ β → E} {B d : ℝ≥0}
    (hB : 1 ≤ B) (hVX : ∀ i, w (V (Sum.inl i)) ≤ B) (hVU : ∀ k, w (V (Sum.inr k)) ≤ 1)
    (hVX' : ∀ i, w (V' (Sum.inl i)) ≤ B) (hVU' : ∀ k, w (V' (Sum.inr k)) ≤ 1) (hd : ∀ l, w (V l - V' l) ≤ d)
    (n : ℕ) (j : γ ⊕ β) (I : J) :
    w (aeval V (expandedPolynomial p K0 eI ex c0 alK P n j I) - aeval V' (expandedPolynomial p K0 eI ex c0 alK P n j I)) ≤ B ^ Dm * d := by
  rw [aeval_expandedPolynomial, aeval_expandedPolynomial, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_le w fun m hm => ?_
  set a := aeval (fun k => V (Sum.inr k)) (truncatedExpansion p K0 eI ex c0 alK n ((P j I).coeff m))
  set a' := aeval (fun k => V' (Sum.inr k)) (truncatedExpansion p K0 eI ex c0 alK n ((P j I).coeff m))
  set b := ∏ i ∈ m.support, V (Sum.inl i) ^ m i
  set b' := ∏ i ∈ m.support, V' (Sum.inl i) ^ m i
  have e : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    calc w (a - a') * w b ≤ d * B ^ Dm :=
          mul_le_mul' (valuation_aeval_truncatedExpansion_sub_le w h1 h0 hVU hVU' (fun k => hd _) n _) (valuation_prod_pow_le_of_sum_le w hB hVX m (hdeg j I m hm))
      _ = B ^ Dm * d := mul_comm _ _
  · rw [map_mul]
    calc w a' * w (b - b') ≤ 1 * (B ^ Dm * d) :=
          mul_le_mul' (valuation_aeval_truncatedExpansion_le_one w h1 h0 hVU' n _) (valuation_prod_pow_sub_prod_pow_le w hB hVX hVX' hd m (hdeg j I m hm))
      _ = B ^ Dm * d := one_mul _

theorem valuation_aeval_systemRightSide_sub_le [Fact p.Prime] [CharP E p] (h1 : ∀ c, w (alK c : E) ≤ 1) (h0 : ∀ i, w (c0 i : E) ≤ 1)
    {Tb : ℝ≥0} (hT : ∀ I, w (T I : E) ≤ Tb) {V V' : γ ⊕ β → E} {B d : ℝ≥0}
    (hB : 1 ≤ B) (hVX : ∀ i, w (V (Sum.inl i)) ≤ B) (hVU : ∀ k, w (V (Sum.inr k)) ≤ 1)
    (hVX' : ∀ i, w (V' (Sum.inl i)) ≤ B) (hVU' : ∀ k, w (V' (Sum.inr k)) ≤ 1) (hd : ∀ l, w (V l - V' l) ≤ d)
    (n : ℕ) (j : γ ⊕ β) :
    w (aeval V (systemRightSide p K0 eI ex c0 alK P T n j) - aeval V' (systemRightSide p K0 eI ex c0 alK P T n j)) ≤ Tb * (B ^ Dm * d) ^ p := by
  rw [aeval_systemRightSide, aeval_systemRightSide, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_le w fun I _ => ?_
  rw [← mul_sub, ← sub_pow_char, map_mul, map_pow]
  exact mul_le_mul' (hT I) (pow_le_pow_left' (valuation_aeval_expandedPolynomial_sub_le w Dm hdeg h1 h0 hB hVX hVU hVX' hVU' hd n j I) _)

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation
