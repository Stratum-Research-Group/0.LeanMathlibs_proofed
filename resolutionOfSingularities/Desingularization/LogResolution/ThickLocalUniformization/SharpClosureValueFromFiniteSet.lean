import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ThickLocalUniformization.SimpleZeroTruncation
open MvPolynomial Filter Topology

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds

theorem sharpClosureValueFromFiniteSet : SharpClosureValueFromFiniteSet.{u} := by
  classical
  rintro Ω _ _ _ κ L hκL hsol hc ⟨x, hxL, hx0, hx1⟩ _ ⟨S, y, j₀, hy, rfl⟩ hz1
  obtain ⟨θ, h0, h1, hθ'⟩ := exists_pos_lt_one_forall_le_of_lt_one (fun p : Σ l, Fin (S.n l) => ‖y (S.arg p.1 p.2)‖) fun p => hy.2.1 p.1 p.2
  have hθ : ∀ l i, ‖y (S.arg l i)‖ ≤ θ := fun l i => hθ' ⟨l, i⟩
  let ρ := Σ l, Fin (S.n l)
  let σ := (Fin S.m ⊕ ρ) ⊕ ρ
  have hc₀ : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
  choose ck hck hkey using fun k => exists_isFirstOrderExpansion_and_isCloseWithin_aeval (σ := σ) (m := S.m) (mappedEquation S k) (1 + ‖y‖) hc₀
  set c : ℝ := 1 + ∑ k, ck k with hcdef
  have hck0 : ∀ k, 0 ≤ ck k := fun k => zero_le_one.trans (hck k)
  have hc1 : 1 ≤ c := by have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hck0 k; linarith
  have hcc : ∀ k, ck k ≤ c := fun k => by
    have := Finset.single_le_sum (f := ck) (fun k _ => hck0 k) (Finset.mem_univ k); linarith
  set δ := ‖(S.jacobian y).det‖ with hδdef
  have hδ : 0 < δ := norm_pos_iff.2 hy.2.2.2
  have hcm : 0 < c ^ S.m := by positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (lt_min h0 (by positivity : 0 < δ / (4 * c ^ S.m * c))) hx1
  set lam := x ^ N with hlam
  have hl0 : lam ≠ 0 := pow_ne_zero _ hx0
  have hlp : 0 < ‖lam‖ := norm_pos_iff.2 hl0
  have hlθ : ‖lam‖ ≤ θ := by rw [hlam, norm_pow]; exact hN.le.trans (min_le_left _ _)
  have hlδ : ‖lam‖ ≤ δ / (4 * c ^ S.m * c) := by rw [hlam, norm_pow]; exact hN.le.trans (min_le_right _ _)
  have hl1 : ‖lam‖ ≤ 1 := hlθ.trans h1.le
  have hlL : lam ∈ L := pow_mem hxL _
  set β := ‖lam‖ * δ / (4 * c ^ S.m) with hβdef
  obtain ⟨M, t, htL, hM, hv, hJ, hyt⟩ := exists_truncation_approximating_isSimpleZero S hc h0 h1 y hy hθ (c := c) (β := β) (by positivity) hlp
  have hnt : ∀ i (r : ℝ), ‖y i‖ ≤ r → ‖lam‖ ≤ r → ‖t i‖ ≤ r := fun i r a b => by
    rw [show t i = y i + -(y i - t i) by ring]
    exact norm_add_le_of_norm_le a (by rw [norm_neg]; exact (hyt i).le.trans b)
  have htθ : ∀ l i, ‖t (S.arg l i)‖ ≤ θ := fun l i => hnt _ _ (hθ l i) hlθ
  let W : Fin S.m → MvPolynomial σ Ω := fun a => X (Sum.inl (Sum.inl a))
  have hW : ∀ a, CoeffNormLe 1 (W a) := fun a => coeffNormLe_X _
  let Yp : Fin S.m → MvPolynomial σ Ω := fun a => C (t a) + C lam * W a
  have hYT : ∀ a (r : ℝ), 1 ≤ r → ‖t a‖ ≤ r → IsFirstOrderExpansion lam W r (Yp a) (t a) (Pi.single a 1) := fun a r hr ha => by
    refine ⟨ha, fun b => ?_, ?_⟩
    · rw [Pi.single_apply]; split_ifs
      · simpa using hr
      · simpa using zero_le_one.trans hr
    · rw [linearForm_piSingle_one, show Yp a - C (t a) - C lam * W a = 0 by simp only [Yp]; ring]
      exact coeffNormLe_zero (by positivity)
  let u : Fin S.m ⊕ Fin S.r → MvPolynomial σ Ω := Sum.elim Yp fun l => aeval (Yp ∘ S.arg l) (truncatedSeries S M l)
  let u' : Fin S.m ⊕ Fin S.r → MvPolynomial σ Ω := Sum.elim Yp fun l =>
    aeval (Yp ∘ S.arg l) (truncatedSeries S M l) + ∑ i, Yp (S.arg l i) ^ (M + 1) * X (Sum.inr ⟨l, i⟩)
  have hT1 : ∀ l, IsFirstOrderExpansion lam W 1 (u (Sum.inr l)) (truncatedValues S M t (Sum.inr l)) (truncatedLinearTerms S M t (Sum.inr l)) := fun l =>
    isFirstOrderExpansion_one_aeval_sum_monomial hl1 hW (Yp ∘ S.arg l) (t ∘ S.arg l) (fun i => Pi.single (S.arg l i) 1)
      (fun i => hYT _ 1 le_rfl ((htθ l i).trans h1.le)) _ _ fun d => hc _
  have hTu : ∀ i, IsFirstOrderExpansion lam W (1 + ‖y‖) (u i) (truncatedValues S M t i) (truncatedLinearTerms S M t i) := by
    rintro (a | l)
    · exact hYT a _ hc₀ (hnt a _ ((norm_le_pi_norm y a).trans (by linarith)) (hl1.trans hc₀))
    · exact (hT1 l).mono hc₀
  have hη : 0 ≤ θ ^ (M + 1) := by positivity
  have hDu : ∀ i, IsCloseWithin (1 + ‖y‖) (θ ^ (M + 1)) (u i) (u' i) := by
    rintro (a | l)
    · refine ⟨(hTu _).coeffNormLe hl1 hW, (hTu (Sum.inl a)).coeffNormLe hl1 hW, ?_⟩
      rw [show u' (Sum.inl a) - u (Sum.inl a) = 0 from sub_self _]; exact coeffNormLe_zero (by positivity)
    · have hs : CoeffNormLe (θ ^ (M + 1)) (∑ i, Yp (S.arg l i) ^ (M + 1) * (X (Sum.inr ⟨l, i⟩) : MvPolynomial σ Ω)) :=
        coeffNormLe_sum _ _ hη fun i _ => by
          have : CoeffNormLe θ (Yp (S.arg l i)) := (coeffNormLe_C (htθ l i)).add (by simpa using (coeffNormLe_C hlθ).mul (hW _))
          simpa using (this.pow (M + 1)).mul (coeffNormLe_X (Sum.inr ⟨l, i⟩))
      refine ⟨(hTu _).coeffNormLe hl1 hW, ((hTu (Sum.inr l)).coeffNormLe hl1 hW).add
        (hs.mono ((pow_le_one₀ h0.le h1.le).trans hc₀)), ?_⟩
      rw [show u' (Sum.inr l) - u (Sum.inr l) = _ from add_sub_cancel_left _ _]
      exact hs.mono (le_mul_of_one_le_left hη hc₀)
  have hK := fun k => hkey k lam W _ u u' _ _ hl1 hW hη hTu hDu
  set A := truncatedJacobian S M t with hA
  have hAe : ∀ k a, ‖A k a‖ ≤ c := fun k a => ((hK k).1.2.1 a).trans (hcc k)
  have hA0 : A.det ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hJ)
  obtain ⟨hdL, haL⟩ := det_mem_and_adjugate_mem A (truncatedJacobian_mem S hκL M t htL)
  let row : Fin S.m → MvPolynomial σ Ω := fun j => C (lam * A.det)⁻¹ * ∑ k, C (A.adjugate j k) * aeval u' (mappedEquation S k)
  let E : Fin S.m ⊕ ρ → MvPolynomial σ Ω := Sum.elim (fun j => row j - W j) fun p => -(C lam * W (S.arg p.1 p.2))
  have hE : ∀ j, CoeffNormLe (max (1 / 2) θ) (E j) := by
    rintro (j | p)
    · have e : row j - W j = C (lam * A.det)⁻¹ * ∑ k, C (A.adjugate j k) *
          ((aeval u' (mappedEquation S k) - aeval u (mappedEquation S k)) + ((aeval u (mappedEquation S k) - C (eval (truncatedValues S M t) (mappedEquation S k)) -
            C lam * linearForm W (A k)) + C (eval (truncatedValues S M t) (mappedEquation S k)))) := by
        have e1 : W j = C (lam * A.det)⁻¹ * (C lam * ∑ k, C (A.adjugate j k) * linearForm W (A k)) := by
          rw [sum_C_adjugate_mul_linearForm, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_assoc, inv_mul_cancel₀ (mul_ne_zero hl0 hA0),
            map_one, one_mul]
        simp only [row]
        conv_lhs => rw [e1]
        rw [← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
        congr 1
        exact Finset.sum_congr rfl fun k _ => by ring
      show CoeffNormLe _ (row j - W j)
      rw [e]
      have hb : ∀ k, CoeffNormLe β ((aeval u' (mappedEquation S k) - aeval u (mappedEquation S k)) + ((aeval u (mappedEquation S k) - C (eval (truncatedValues S M t) (mappedEquation S k)) -
            C lam * linearForm W (A k)) + C (eval (truncatedValues S M t) (mappedEquation S k)))) := fun k => by
        refine ((hK k).2.2.2.mono ((mul_le_mul_of_nonneg_right (hcc k) hη).trans hM)).add
          (((hK k).1.2.2.mono ?_).add (coeffNormLe_C (hv k)))
        calc ck k * ‖lam‖ ^ 2 ≤ c * (‖lam‖ * (δ / (4 * c ^ S.m * c))) := by
              rw [sq]; exact mul_le_mul (hcc k) (mul_le_mul_of_nonneg_left hlδ hlp.le) (by positivity) (by positivity)
          _ = β := by rw [hβdef]; field_simp
      have hi : ‖(lam * A.det)⁻¹‖ ≤ (‖lam‖ * (δ / 2))⁻¹ := by
        rw [norm_inv, norm_mul]
        exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hJ hlp.le)
      refine ((coeffNormLe_C hi).mul (coeffNormLe_sum _ _ (by positivity) fun k _ => (coeffNormLe_C (norm_adjugate_apply_le hc1 A hAe j k)).mul (hb k))).mono ?_
      refine le_trans (le_of_eq ?_) (le_max_left _ _)
      rw [hβdef]; field_simp; ring
    · exact (((coeffNormLe_C hlθ).mul (hW _)).neg).mono (by simp)
  have hYL : ∀ a, Yp a ∈ mvPolynomialWithCoeffsIn L σ := fun a => add_mem (C_mem_mvPolynomialWithCoeffsIn (htL a)) (mul_mem (C_mem_mvPolynomialWithCoeffsIn hlL) (X_mem_mvPolynomialWithCoeffsIn _))
  have hEL : ∀ j, E j ∈ mvPolynomialWithCoeffsIn L σ := by
    rintro (j | p)
    · refine sub_mem (mul_mem (C_mem_mvPolynomialWithCoeffsIn (inv_mem (mul_mem hlL hdL))) (sum_mem fun k _ => mul_mem (C_mem_mvPolynomialWithCoeffsIn (haL j k))
        (aeval_mem_mvPolynomialWithCoeffsIn (mappedEquation_mem_mvPolynomialWithCoeffsIn S k) _ ?_))) (X_mem_mvPolynomialWithCoeffsIn _)
      rintro (a | l)
      · exact hYL a
      · exact add_mem (aeval_mem_mvPolynomialWithCoeffsIn (truncatedSeries_mem_mvPolynomialWithCoeffsIn S hκL M l) _ fun i => hYL _)
          (sum_mem fun i _ => mul_mem (pow_mem (hYL _) _) (X_mem_mvPolynomialWithCoeffsIn _))
    · exact neg_mem (mul_mem (C_mem_mvPolynomialWithCoeffsIn hlL) (X_mem_mvPolynomialWithCoeffsIn _))
  let cc : Fin S.m ⊕ ρ → Ω := Sum.elim (fun _ => 0) fun p => t (S.arg p.1 p.2)
  let Y : Fin S.m ⊕ ρ → Ω := Sum.elim (fun a => (y a - t a) / lam) fun p => y (S.arg p.1 p.2)
  have hε : max (1 / 2 : ℝ) θ < 1 := max_lt (by norm_num) h1
  refine ⟨(Finset.univ.biUnion fun j => (E j).support.image fun d => coeff d (E j)) ∪
    (Finset.univ.image cc ∪ {t j₀, lam}), fun w hw => ?_, fun B _ hκ hB hT => ?_⟩
  · simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with ⟨j, -, d, -, rfl⟩ | ⟨j, -, rfl⟩ | rfl | rfl
    · exact ⟨coeff_mem_of_mem_mvPolynomialWithCoeffsIn (hEL j) d, (hE j d).trans hε.le⟩
    · rcases j with a | p
      · exact ⟨zero_mem _, by simp [cc]⟩
      · exact ⟨htL _, (htθ _ _).trans h1.le⟩
    · exact ⟨htL _, hnt _ _ hz1 hl1⟩
    · exact ⟨hlL, hl1⟩
  have hyv : y j₀ = t j₀ + lam * Y (Sum.inl j₀) := by simp only [Y, Sum.elim_inl]; field_simp; ring
  rw [hyv]
  refine isPresentedFunctionValue_add_mul_of_solution κ hsol B hκ hB (fun p : ρ => S.n p.1) (fun p i => Sum.inr ⟨p.1, i⟩) (fun p => tailSeries M (S.φ p.1) p.2) E cc Y _ hε hE
    (fun j d => ?_) (fun j => hT (by simp)) (fun p i => (htθ _ _).trans_lt h1) ?_ ?_ _ _ (hT (by simp)) (hT (by simp)) _ rfl
  · by_cases hd : d ∈ (E j).support
    · exact hT (by
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image]
        exact Or.inl ⟨j, Finset.mem_univ _, d, hd, rfl⟩)
    · rw [notMem_support_iff.1 hd]; exact zero_mem _
  · rintro (a | p)
    · simp only [Y, cc, Sum.elim_inl, sub_zero, norm_div]
      exact (div_lt_one hlp).2 (hyt a)
    · exact (hyt _).trans_le hl1
  · set ev : σ → Ω := Sum.elim Y fun p : ρ => ∑' d : Fin (S.n p.1) →₀ ℕ,
      ((tailSeries M (S.φ p.1) p.2 d : κ) : Ω) * ∏ i, Y (Sum.inr ⟨p.1, i⟩) ^ d i with hev
    have hWv : ∀ a, eval ev (W a) = (y a - t a) / lam := fun a => by simp [W, hev, Y]
    have hYv : ∀ a, eval ev (Yp a) = y a := fun a => by
      simp only [Yp, map_add, map_mul, eval_C, hWv]; field_simp; ring
    have hu : (fun i => eval ev (u' i)) = Sum.elim y (S.seriesValue y) := by
      funext i
      rcases i with a | l
      · exact hYv a
      · have e1 : (fun i => eval ev ((Yp ∘ S.arg l) i)) = y ∘ S.arg l := funext fun i => hYv _
        simp only [u', Sum.elim_inr, map_add, map_sum, map_mul, map_pow, hYv, eval_X, eval_aeval, e1, eval_truncatedSeries, PowerSeriesSystem.seriesValue]
        refine Eq.trans ?_ (tsum_eq_sum_box_add_tailSeries h0.le h1 (fun d => (S.φ l d : Ω)) (fun d => hc _) (y ∘ S.arg l) (hθ l) M).symm
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        simp only [hev, Sum.elim_inr]
        refine tsum_congr fun d => ?_
        congr 1
        unfold tailSeries; split_ifs <;> simp
    rintro (j | p)
    · have hG : ∀ k, eval ev (aeval u' (mappedEquation S k)) = 0 := fun k => by
        rw [eval_aeval, hu, mappedEquation, eval_map]; exact hy.2.2.1 k
      show (y j - t j) / lam - 0 + eval ev (row j - W j) = 0
      simp only [row, map_sub, map_mul, map_sum, hG, hWv, mul_zero, Finset.sum_const_zero]; ring
    · show y (S.arg p.1 p.2) - t (S.arg p.1 p.2) + eval ev (-(C lam * W (S.arg p.1 p.2))) = 0
      simp only [map_neg, map_mul, eval_C, hWv]; field_simp; ring

end Desingularization.LogResolution.ThickLocalUniformization
