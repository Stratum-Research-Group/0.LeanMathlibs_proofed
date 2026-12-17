import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.FrobeniusApproximation
import Desingularization.LogResolution.AbhyankarInequality.ValuationCompletionEmbedding
import Desingularization.LogResolution.PurelyInseparableApproximation.SpectralNorm
import Desingularization.LogResolution.ValuationCharts.NewtonIteration
open scoped NNReal IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace MinpolyRootDistance
open Desingularization.LogResolution.Henselization.IsometricConjugates Desingularization.LogResolution.DeckTransformations.RestrictedSeriesEvaluation

variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

omit hp [CharP Ω p] in
theorem infDist_le_of_mem (E : Subfield Ω) {z c : Ω} (hc : c ∈ E) : infDist w z E ≤ w (z - c) :=
  ciInf_le (OrderBot.bddBelow _) (⟨c, hc⟩ : (E : Set Ω))

omit hp [CharP Ω p] in
theorem exists_map_eq_of_coeff_mem (E : Subfield Ω) (P : Polynomial Ω) (hc : ∀ i, P.coeff i ∈ E) :
    ∃ Q : E[X], Q.map (algebraMap E Ω) = P := by
  have : P ∈ lifts (algebraMap E Ω) := by
    rw [lifts_iff_coeff_lifts]; intro n; exact ⟨⟨_, hc n⟩, rfl⟩
  exact (mem_lifts _).1 this

omit hp [CharP Ω p] in
theorem isIntegral_of_eval_eq_zero (E : Subfield Ω) {P : Polynomial Ω} (hP : P ≠ 0) (hc : ∀ i, P.coeff i ∈ E) {τ : Ω}
    (hτ : P.eval τ = 0) : IsIntegral E τ := by
  obtain ⟨Q, hQ⟩ := exists_map_eq_of_coeff_mem E P hc
  have hQ0 : Q ≠ 0 := by rintro rfl; exact hP (by simp [← hQ])
  exact (show IsAlgebraic E τ from ⟨Q, hQ0, by rw [aeval_def, eval₂_eq_eval_map, hQ, hτ]⟩).isIntegral

omit hp [CharP Ω p] in
theorem le_one_of_isIntegral_of_trivial_on_base (E : Subfield Ω) (htriv : ∀ c ∈ E, c ≠ 0 → w c = 1) {y : Ω}
    (hy : IsIntegral E y) : w y ≤ 1 := by
  apply Desingularization.LogResolution.LocalMonomialization.valuation_le_one_of_monic_of_eval_eq_zero (w := w) (P := (minpoly E y).map (algebraMap E Ω))
    ((minpoly.monic hy).map _)
  · intro i
    rw [coeff_map]
    show w (((minpoly E y).coeff i : E) : Ω) ≤ 1
    by_cases h : (((minpoly E y).coeff i : E) : Ω) = 0
    · rw [h, map_zero]; exact zero_le_one
    · exact (htriv _ ((minpoly E y).coeff i).2 h).le
  · rw [eval_map, ← aeval_def, minpoly.aeval]

omit hp [CharP Ω p] in
theorem eq_one_of_isIntegral_of_trivial_on_base (E : Subfield Ω) (htriv : ∀ c ∈ E, c ≠ 0 → w c = 1) {y : Ω}
    (hy : IsIntegral E y) (hy0 : y ≠ 0) : w y = 1 := by
  have h1 := le_one_of_isIntegral_of_trivial_on_base w E htriv hy
  have h2 := le_one_of_isIntegral_of_trivial_on_base w E htriv hy.inv
  rw [map_inv₀] at h2
  have hpos : 0 < w y := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hy0)
  exact le_antisymm h1 ((inv_le_one₀ hpos).1 h2)

omit hp in
theorem algebraMap_neg_nextCoeff_eq_sum_aroots {K L : Type*} [Field K] [Field L] [Algebra K L] (μ : K[X]) (hm : μ.Monic)
    (hs : (μ.map (algebraMap K L)).Splits) :
    algebraMap K L (-μ.nextCoeff) = (μ.aroots L).sum := by
  have h := hs.nextCoeff_eq_neg_sum_roots_of_monic (hm.map _)
  rw [nextCoeff_map (algebraMap K L).injective] at h
  rw [map_neg, h, neg_neg]

theorem natCast_ne_zero_of_pos_of_lt_char {L : Type*} [Field L] [CharP L p] {m : ℕ} (h0 : 0 < m) (hm : m < p) :
    (m : L) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff L p]
  exact fun h => absurd (Nat.le_of_dvd h0 h) (by omega)

theorem norm_natCast_eq_one_of_pos_of_lt_char {L : Type*} [NormedField L] [CharP L p] {m : ℕ} (h0 : 0 < m) (hm : m < p) :
    ‖(m : L)‖ = 1 := by
  have hz : (m : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => absurd (Nat.le_of_dvd h0 h) (by omega)
  have h := ZMod.pow_card_sub_one_eq_one hz
  have h2 : (m : L) ^ (p - 1) = 1 := by
    have := congrArg (ZMod.castHom (dvd_refl p) L) h
    simpa using this
  have h3 : ‖(m : L)‖ ^ (p - 1) = 1 := by rw [← norm_pow, h2, norm_one]
  have := hp.out.two_le
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 h3

theorem eval_ne_zero_of_natDegree_lt_of_pow_mem [IsAlgClosed Ω] (E : Subfield Ω) (z : Ω) (hzp : z ^ p ∈ E) (hzE : z ∉ E)
    (P : Polynomial Ω) (hP : P ≠ 0) (hdeg : P.natDegree < p) (hc : ∀ i, P.coeff i ∈ E) (hz : P.eval z = 0) :
    False := by
  have hpos := hp.out.pos
  have hzi : IsIntegral E z := IsIntegral.of_pow hpos (by
    have : z ^ p = algebraMap E Ω ⟨z ^ p, hzp⟩ := rfl
    rw [this]; exact isIntegral_algebraMap)
  obtain ⟨Q, hQ⟩ := exists_map_eq_of_coeff_mem E P hc
  have hQ0 : Q ≠ 0 := by rintro rfl; exact hP (by simp [← hQ])
  have hQz : aeval z Q = 0 := by rw [aeval_def, eval₂_eq_eval_map, hQ, hz]
  set μ := minpoly E z
  have hdvd : μ ∣ Q := minpoly.dvd E z hQz
  have hdegQ : Q.natDegree = P.natDegree := by
    rw [← hQ, natDegree_map_eq_of_injective (algebraMap E Ω).injective]
  have hμdeg : μ.natDegree < p := (natDegree_le_of_dvd hdvd hQ0).trans_lt (hdegQ ▸ hdeg)
  have hμpos : 0 < μ.natDegree := minpoly.natDegree_pos hzi
  have hdvd2 : μ ∣ X ^ p - C ⟨z ^ p, hzp⟩ := minpoly.dvd E z (by simp; exact sub_self (z ^ p))
  have hs : (μ.map (algebraMap E Ω)).Splits := IsAlgClosed.splits _
  have hroots : ∀ r ∈ μ.aroots Ω, r = z := by
    intro r hr
    have h1 : aeval r μ = 0 := (mem_aroots.1 hr).2
    obtain ⟨g, hg⟩ := hdvd2
    have h2 : aeval r (X ^ p - C (⟨z ^ p, hzp⟩ : E)) = 0 := by rw [hg, map_mul, h1, zero_mul]
    have h3 : (r - z) ^ p = 0 := by
      rw [sub_pow_char, sub_eq_zero]
      have h2' : r ^ p = algebraMap E Ω ⟨z ^ p, hzp⟩ := by simpa [sub_eq_zero] using h2
      exact h2'
    exact sub_eq_zero.1 (pow_eq_zero_iff hpos.ne' |>.1 h3)
  have hcard : Multiset.card (μ.aroots Ω) = μ.natDegree := by
    rw [← hs.natDegree_eq_card_roots, natDegree_map_eq_of_injective (algebraMap E Ω).injective]
  have hsum : (μ.aroots Ω).sum = (μ.natDegree : Ω) * z := by
    rw [Multiset.eq_replicate_of_mem hroots, Multiset.sum_replicate, hcard, nsmul_eq_mul]
  have hmean := algebraMap_neg_nextCoeff_eq_sum_aroots μ (minpoly.monic hzi) hs
  rw [hsum] at hmean
  have hne := natCast_ne_zero_of_pos_of_lt_char (p := p) (L := Ω) hμpos hμdeg
  have hzeq : z = algebraMap E Ω (-μ.nextCoeff / μ.natDegree) := by
    rw [map_div₀, hmean, map_natCast, mul_div_cancel_left₀ _ hne]
  exact hzE (hzeq ▸ (-μ.nextCoeff / μ.natDegree : E).2)

omit [CharP Ω p] in
theorem isIntegral_of_pow_mem (E : Subfield Ω) {z : Ω} (hzp : z ^ p ∈ E) : IsIntegral E z :=
  IsIntegral.of_pow hp.out.pos (by
    have : z ^ p = algebraMap E Ω ⟨z ^ p, hzp⟩ := rfl
    rw [this]; exact isIntegral_algebraMap)

theorem norm_pow_sub_eq_of_mem_aroots_minpoly (F : Subfield (ValuationCompletion w)) [CompleteSpace F] (x0 : F) (h1 : 1 < ‖(x0 : ValuationCompletion w)‖)
    {α : ValuationCompletion w} (hα : IsIntegral F α) {r : ValuationCompletion w} (hr : r ∈ (minpoly F α).aroots (ValuationCompletion w)) (c : F) :
    ‖r ^ p - (c : ValuationCompletion w)‖ = ‖α ^ p - (c : ValuationCompletion w)‖ := by
  letI : NontriviallyNormedField F :=
    { (inferInstance : NormedField F) with non_trivial := ⟨x0, h1⟩ }
  have hK : ∀ c : F, ‖algebraMap F (ValuationCompletion w) c‖ = ‖c‖ := fun c => rfl
  let σ := (IntermediateField.algHomAdjoinIntegralEquiv F hα).symm ⟨r, hr⟩
  have hσ : σ (IntermediateField.AdjoinSimple.gen F α) = r :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen F hα ⟨r, hr⟩
  let x : F⟮α⟯ := IntermediateField.AdjoinSimple.gen F α ^ p - algebraMap F _ c
  have hx := norm_adjoinSimple_algHom_apply_eq hK α hα σ x
  have e1 : σ x = r ^ p - (c : ValuationCompletion w) := by
    simp only [x, map_sub, map_pow, AlgHom.commutes, hσ]; rfl
  have e2 : ((x : F⟮α⟯) : ValuationCompletion w) = α ^ p - (c : ValuationCompletion w) := by
    simp [x]; rfl
  rw [e1, e2] at hx
  exact hx

theorem infDist_le_sub_root_of_one_lt [IsAlgClosed Ω] (E : Subfield Ω) (z : Ω) (hzp : z ^ p ∈ E)
    (x0 : Ω) (hx0 : x0 ∈ E) (h1 : 1 < w x0)
    (P : Polynomial Ω) (hP : P ≠ 0) (hdeg : P.natDegree < p) (hc : ∀ i, P.coeff i ∈ E) (τ : Ω)
    (hτ : P.eval τ = 0) : infDist w z E ≤ w (z - τ) := by
  by_contra hlt
  push Not at hlt
  haveI : CharP (ValuationCompletion w) p := charP_of_injective_ringHom (toCompletion w).injective p
  let F : Subfield (ValuationCompletion w) := (E.map (toCompletion w)).topologicalClosure
  have hιF : ∀ x ∈ E, toCompletion w x ∈ F := fun x hx =>
    Subfield.le_topologicalClosure _ (Subfield.mem_map.2 ⟨x, hx, rfl⟩)
  haveI : CompleteSpace F := (Subfield.isClosed_topologicalClosure _).completeSpace_coe
  have hl : P.map (toCompletion w) ∈ lifts (algebraMap F (ValuationCompletion w)) := by
    rw [lifts_iff_coeff_lifts]; intro n; rw [coeff_map]; exact ⟨⟨_, hιF _ (hc n)⟩, rfl⟩
  obtain ⟨PF, hPF⟩ := (mem_lifts _).1 hl
  have hPmap0 : P.map (toCompletion w) ≠ 0 := (Polynomial.map_ne_zero_iff (toCompletion w).injective).2 hP
  have hPF0 : PF ≠ 0 := by rintro rfl; exact hPmap0 (by simp [← hPF])
  have hdegF : PF.natDegree = P.natDegree := by
    rw [← natDegree_map_eq_of_injective (algebraMap F (ValuationCompletion w)).injective PF, hPF,
      natDegree_map_eq_of_injective (toCompletion w).injective]
  have hroot : aeval (toCompletion w τ) PF = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hPF, eval_map, eval₂_at_apply, hτ, map_zero]
  have hint : IsIntegral F (toCompletion w τ) := (show IsAlgebraic F (toCompletion w τ) from ⟨PF, hPF0, hroot⟩).isIntegral
  set μ := minpoly F (toCompletion w τ)
  have hdvd : μ ∣ PF := minpoly.dvd F _ hroot
  have hμdeg : μ.natDegree < p := (natDegree_le_of_dvd hdvd hPF0).trans_lt (hdegF ▸ hdeg)
  have hμpos : 0 < μ.natDegree := minpoly.natDegree_pos hint
  have hsP : (PF.map (algebraMap F (ValuationCompletion w))).Splits := by
    rw [hPF]; exact (IsAlgClosed.splits P).map (toCompletion w)
  have hs : (μ.map (algebraMap F (ValuationCompletion w))).Splits :=
    Splits.of_dvd hsP (by rw [hPF]; exact hPmap0) (Polynomial.map_dvd (algebraMap F (ValuationCompletion w)) hdvd)
  have hconj : ∀ r ∈ μ.aroots (ValuationCompletion w), ‖r - toCompletion w z‖ = w (τ - z) := by
    intro r hr
    have hx : ‖r ^ p - toCompletion w (z ^ p)‖ = ‖(toCompletion w τ) ^ p - toCompletion w (z ^ p)‖ :=
      norm_pow_sub_eq_of_mem_aroots_minpoly w F ⟨toCompletion w x0, hιF x0 hx0⟩ (by rw [norm_toCompletion]; exact_mod_cast h1) hint hr
        ⟨toCompletion w (z ^ p), hιF _ hzp⟩
    rw [map_pow, ← sub_pow_char, ← sub_pow_char, norm_pow, norm_pow, ← map_sub, norm_toCompletion] at hx
    exact (pow_left_inj₀ (norm_nonneg _) (NNReal.coe_nonneg _) hp.out.ne_zero).1 hx
  have hcard : Multiset.card (μ.aroots (ValuationCompletion w)) = μ.natDegree := by
    rw [← hs.natDegree_eq_card_roots, natDegree_map_eq_of_injective (algebraMap F (ValuationCompletion w)).injective]
  have hne0 : μ.aroots (ValuationCompletion w) ≠ 0 := by
    intro h; rw [h, Multiset.card_zero] at hcard; omega
  obtain ⟨i, hi, hle⟩ :=
    IsUltrametricDist.exists_norm_multiset_sum_le (μ.aroots (ValuationCompletion w)) (f := fun r => r - toCompletion w z)
  have hsum_lt : ‖((μ.aroots (ValuationCompletion w)).map (fun r => r - toCompletion w z)).sum‖ < infDist w z E := by
    refine hle.trans_lt ?_
    rw [hconj i (hi hne0), Valuation.map_sub_swap]; exact_mod_cast hlt
  have hmean := algebraMap_neg_nextCoeff_eq_sum_aroots μ (minpoly.monic hint) hs
  set sF : F := -μ.nextCoeff / μ.natDegree with hsF
  have hsumeq : ((μ.aroots (ValuationCompletion w)).map (fun r => r - toCompletion w z)).sum =
      ((sF : ValuationCompletion w) - toCompletion w z) * (μ.natDegree : ValuationCompletion w) := by
    have e3 : (sF : ValuationCompletion w) = algebraMap F (ValuationCompletion w) (-μ.nextCoeff) / (μ.natDegree : ValuationCompletion w) := by
      rw [hsF, ← map_natCast (algebraMap F (ValuationCompletion w)), ← map_div₀]; rfl
    rw [Multiset.sum_map_sub, Multiset.map_id', Multiset.map_const', Multiset.sum_replicate, hcard,
      nsmul_eq_mul, e3, hmean, sub_mul, div_mul_cancel₀ _ (natCast_ne_zero_of_pos_of_lt_char hμpos hμdeg), mul_comm]
  rw [hsumeq, norm_mul, norm_natCast_eq_one_of_pos_of_lt_char hμpos hμdeg, mul_one] at hsum_lt
  have hmem : (sF : ValuationCompletion w) ∈ closure ((E.map (toCompletion w) : Subfield (ValuationCompletion w)) : Set (ValuationCompletion w)) := sF.2
  have hδpos : (0 : ℝ) < infDist w z E := by
    exact_mod_cast zero_le.trans_lt hlt
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 hmem _ hδpos
  obtain ⟨e, he, rfl⟩ := Subfield.mem_map.1 hy
  rw [dist_eq_norm] at hd
  have key : ‖toCompletion w z - toCompletion w e‖ < infDist w z E := by
    have := IsUltrametricDist.norm_add_le_max (toCompletion w z - sF) ((sF : ValuationCompletion w) - toCompletion w e)
    rw [sub_add_sub_cancel] at this
    refine this.trans_lt (max_lt ?_ hd)
    rw [norm_sub_rev]; exact hsum_lt
  rw [← map_sub, norm_toCompletion] at key
  exact absurd (infDist_le_of_mem w E he) (not_le.2 (by exact_mod_cast key))

theorem infDist_le_sub_root_of_not_mem [IsAlgClosed Ω] (E : Subfield Ω) (z : Ω) (hzp : z ^ p ∈ E) (hzE : z ∉ E)
    (P : Polynomial Ω) (hP : P ≠ 0) (hdeg : P.natDegree < p) (hc : ∀ i, P.coeff i ∈ E) (τ : Ω)
    (hτ : P.eval τ = 0) : infDist w z E ≤ w (z - τ) := by
  by_cases htriv : ∀ c ∈ E, c ≠ 0 → w c = 1
  · have hzi : IsIntegral E z := isIntegral_of_pow_mem E hzp
    have hτi := isIntegral_of_eval_eq_zero E hP hc hτ
    have hz0 : z ≠ 0 := fun h => hzE (h ▸ E.zero_mem)
    have hne : z - τ ≠ 0 := by
      intro h; rw [sub_eq_zero] at h; subst h; exact eval_ne_zero_of_natDegree_lt_of_pow_mem E z hzp hzE P hP hdeg hc hτ
    rw [eq_one_of_isIntegral_of_trivial_on_base w E htriv (hzi.sub hτi) hne]
    calc infDist w z E ≤ w (z - 0) := infDist_le_of_mem w E E.zero_mem
      _ = 1 := by rw [sub_zero]; exact eq_one_of_isIntegral_of_trivial_on_base w E htriv hzi hz0
  · push Not at htriv
    obtain ⟨c, hcE, hc0, hc1⟩ := htriv
    obtain ⟨x0, hx0, h1⟩ : ∃ x0 ∈ E, 1 < w x0 := by
      rcases lt_or_gt_of_ne hc1 with h | h
      · refine ⟨c⁻¹, inv_mem hcE, ?_⟩
        have hpos : 0 < w c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hc0)
        rw [map_inv₀]; exact (one_lt_inv₀ hpos).2 h
      · exact ⟨c, hcE, h⟩
    exact infDist_le_sub_root_of_one_lt w E z hzp x0 hx0 h1 P hP hdeg hc τ hτ

omit hp [CharP Ω p] in
theorem eval_derivative_prod_mul_le_eval_prod (z : Ω) (δ : ℝ≥0) (s : Multiset Ω) (hs : ∀ τ ∈ s, δ ≤ w (z - τ)) :
    w ((derivative (s.map (fun τ => X - C τ)).prod).eval z) * δ ≤
      w ((s.map (fun τ => X - C τ)).prod.eval z) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha := hs a (Multiset.mem_cons_self a t)
    have ht := ih (fun τ h => hs τ (Multiset.mem_cons_of_mem h))
    set T := (t.map (fun τ => X - C τ)).prod with hT
    rw [Multiset.map_cons, Multiset.prod_cons, derivative_mul]
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero, eval_add, eval_mul, eval_one,
      one_mul, eval_sub, eval_X, eval_C]
    refine (mul_le_mul_of_nonneg_right (w.map_add _ _) zero_le).trans ?_
    rw [max_mul_of_nonneg _ _ zero_le]
    refine max_le ?_ ?_
    · rw [map_mul, mul_comm (w (z - a))]; exact mul_le_mul_of_nonneg_left ha zero_le
    · rw [map_mul, map_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left ht zero_le

end MinpolyRootDistance

variable (p : ℕ) [Fact p.Prime]

theorem inseparableRootFreeAndDerivBound : InseparableRootFreeAndDerivBound.{u} p := by
  intro Ω _ _ _ w hw E z hzp hzE hδ
  have h1 : ∀ P : Polynomial Ω, P ≠ 0 → P.natDegree < p → (∀ i, P.coeff i ∈ E) → ∀ τ, P.eval τ = 0 →
      infDist w z E ≤ w (z - τ) :=
    fun P hP hdeg hc τ hτ => MinpolyRootDistance.infDist_le_sub_root_of_not_mem w E z hzp hzE P hP hdeg hc τ hτ
  refine ⟨h1, ?_⟩
  intro c hc
  set G : Polynomial Ω := ∑ j : Fin p, C (c j) * X ^ (j : ℕ) with hGdef
  have hGz : G.eval z = ∑ j : Fin p, c j * z ^ (j : ℕ) := by simp [G, eval_finsetSum]
  have hG'z : (derivative G).eval z = ∑ j : Fin p, ((j : ℕ) : Ω) * c j * z ^ ((j : ℕ) - 1) := by
    simp only [G, derivative_sum, derivative_C_mul_X_pow, eval_finsetSum, eval_mul, eval_C, eval_pow,
      eval_X]
    refine Finset.sum_congr rfl (fun j _ => by push_cast; ring)
  rw [← hGz, ← hG'z]
  by_cases hG0 : G = 0
  · simp [hG0]
  have hcG : ∀ i, G.coeff i ∈ E := by
    intro i
    simp only [G, finsetSum_coeff, coeff_C_mul_X_pow]
    exact Subfield.sum_mem _ (fun j _ => by split_ifs; exacts [hc j, E.zero_mem])
  have hdegG : G.natDegree < p := by
    have := (Fact.out : p.Prime).pos
    have : G.natDegree ≤ p - 1 := natDegree_sum_le_of_forall_le _ _
      (fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by have := j.2; omega))
    omega
  have hsplit := IsAlgClosed.splits G
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C hsplit.natDegree_eq_card_roots.symm
  rw [← hfac, derivative_C_mul]
  simp only [eval_mul, eval_C, map_mul]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (MinpolyRootDistance.eval_derivative_prod_mul_le_eval_prod w z _ G.roots (fun τ hτ => h1 G hG0 hdegG hcG τ ?_)) zero_le
  exact (mem_roots hG0).1 hτ

def ExistsDerivationBoundOfDistToPthPowers : Prop :=
  ∀ (K : Type u) [Field K] [CharP K p] (v : Valuation K ℝ≥0) (m : ℕ) (t : Fin m → K),
    PBasisAndFrobeniusFiniteness.IsPBasis p t → (∀ i, v (t i) ≤ 1) → ∀ (a : K) (δ : ℝ≥0), 0 < δ → (∀ b : K, δ ≤ v (a - b ^ p)) →
    ∀ C : ℝ≥0, 1 < C → ∃ D : Derivation ℤ K K, D a = 1 ∧ ∀ i, v (D (t i)) * δ ≤ C * v (t i)

namespace DerivationPBasis

variable {p} {K : Type u} [Field K] [CharP K p]

theorem apply_eq_zero_of_isPBasis {m : ℕ} {t : Fin m → K} (hB : PBasisAndFrobeniusFiniteness.IsPBasis p t) (D : Derivation ℤ K K)
    (hD : ∀ i, D (t i) = 0) (f : K) : D f = 0 := by
  obtain ⟨c, hc, -⟩ := hB f
  have hpow : ∀ x : K, D (x ^ p) = 0 := by
    intro x
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero, zero_smul]
  have hmon : ∀ I, D (PBasisAndFrobeniusFiniteness.pMonomial p t I) = 0 := by
    intro I
    unfold PBasisAndFrobeniusFiniteness.pMonomial
    refine Finset.prod_induction _ (fun x => D x = 0) (fun x y hx hy => ?_) (Derivation.map_one_eq_zero D)
      (fun i _ => ?_)
    · rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
    · rw [Derivation.leibniz_pow, hD i, smul_zero, smul_zero]
  rw [hc, map_sum]
  refine Finset.sum_eq_zero (fun I _ => ?_)
  rw [Derivation.leibniz, hpow, hmon, smul_zero, smul_zero, add_zero]

theorem derivation_sum_apply {ι : Type*} (s : Finset ι) (D : ι → Derivation ℤ K K) (x : K) :
    (∑ i ∈ s, D i) x = ∑ i ∈ s, D i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

end DerivationPBasis

theorem distToPthPowersLeSupDerivation_of_existsDerivationBound (hExistsDerivationBound : ExistsDerivationBoundOfDistToPthPowers.{u} p) : DistToPthPowersLeSupDerivation.{u} p := by
  intro K _ _ v m t isLog hB hlog hle d hd a
  set S := Finset.univ.sup (fun i => v (d i a))
  set δ := ⨅ b : K, v (a - b ^ p)
  have hδb : ∀ b : K, δ ≤ v (a - b ^ p) := fun b => ciInf_le (OrderBot.bddBelow _) b
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ δ) with h0 | hδpos
  · rw [← h0]; exact zero_le
  apply NNReal.le_of_forall_lt_one_mul_le
  intro c hc1
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ c) with hc0 | hcpos
  · rw [← hc0, zero_mul]; exact zero_le
  have hC : 1 < c⁻¹ := one_lt_inv₀ hcpos |>.2 hc1
  obtain ⟨D, hDa, hDt⟩ := hExistsDerivationBound K v m t hB hle a δ hδpos hδb c⁻¹ hC
  let coef : Fin m → K := fun i => if isLog i = true then D (t i) / t i else D (t i)
  have hDeq : ∀ f, D f = ∑ i, coef i * d i f := by
    intro f
    have h0 := DerivationPBasis.apply_eq_zero_of_isPBasis hB (D - ∑ i, coef i • d i) (fun j => by
      rw [Derivation.sub_apply, DerivationPBasis.derivation_sum_apply]
      simp only [Derivation.smul_apply, smul_eq_mul, hd]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, coef]
      by_cases hj : isLog j = true
      · simp only [hj, if_true]
        rw [div_mul_cancel₀ _ (hlog j hj).2, sub_self]
      · simp only [hj, if_false, Bool.false_eq_true, mul_one, sub_self])
      f
    rw [Derivation.sub_apply, DerivationPBasis.derivation_sum_apply, sub_eq_zero] at h0
    simpa only [Derivation.smul_apply, smul_eq_mul] using h0
  have hcoef : ∀ i, v (coef i) ≤ c⁻¹ / δ := by
    intro i
    rw [le_div_iff₀ hδpos]
    by_cases hi : isLog i = true
    · have ht0 : v (t i) ≠ 0 := (Valuation.ne_zero_iff v).2 (hlog i hi).2
      simp only [coef, hi, if_true, map_div₀]
      rw [div_mul_eq_mul_div, div_le_iff₀ (pos_iff_ne_zero.2 ht0)]
      exact hDt i
    · simp only [coef, hi, if_false, Bool.false_eq_true]
      exact (hDt i).trans (mul_le_of_le_one_right zero_le (hle i))
  have h1 : (1 : ℝ≥0) ≤ c⁻¹ / δ * S := by
    have := hDeq a
    rw [hDa] at this
    have hv : v (1 : K) ≤ c⁻¹ / δ * S := by
      rw [this]
      refine Valuation.map_sum_le v (fun i _ => ?_)
      rw [map_mul]
      exact mul_le_mul' (hcoef i) (Finset.le_sup (f := fun i => v (d i a)) (Finset.mem_univ i))
    rwa [map_one] at hv
  rw [div_mul_eq_mul_div, one_le_div hδpos] at h1
  calc c * δ ≤ c * (c⁻¹ * S) := mul_le_mul_of_nonneg_left h1 zero_le
    _ = S := by rw [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul]

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
