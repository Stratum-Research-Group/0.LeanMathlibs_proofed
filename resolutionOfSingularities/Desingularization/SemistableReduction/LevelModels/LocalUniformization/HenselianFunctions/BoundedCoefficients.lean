import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartMonomials
noncomputable section
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ResidueMonomialDecomposition
namespace GaussLemmaValuation
open MvPowerSeries
theorem mul_lt_mul_of_lt_of_le_of_pos {x y x' y' : ℝ≥0} (h1 : x < x') (h2 : y ≤ y') (hy' : 0 < y') : x * y < x' * y' :=
  calc x * y ≤ x * y' := mul_le_mul' le_rfl h2
    _ < x' * y' := mul_lt_mul_of_pos_right h1 hy'

section
variable {K : Type*} [Field K] (w : Valuation K ℝ≥0) {σ : Type} [Finite σ] [LinearOrder σ]

noncomputable def weightedCoeffValue (r : ℝ≥0) (F : MvPowerSeries σ K) (d : σ →₀ ℕ) : ℝ≥0 := w (coeff d F) * r ^ (Finsupp.degree d)

theorem exists_lexMin_max_weightedCoeffValue (r : ℝ≥0) (hr1 : r < 1) (F : MvPowerSeries σ K) (A : ℝ≥0) (hA : ∀ d, w (coeff d F) ≤ A)
    (d₁ : σ →₀ ℕ) (h1 : 0 < weightedCoeffValue w r F d₁) :
    ∃ d', (∀ d, weightedCoeffValue w r F d ≤ weightedCoeffValue w r F d') ∧ ∀ d, toLex d < toLex d' → weightedCoeffValue w r F d < weightedCoeffValue w r F d' := by
  classical
  have hA0 : 0 < A := lt_of_lt_of_le (pos_iff_ne_zero.mpr (left_ne_zero_of_mul h1.ne')) (hA d₁)
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one (div_pos h1 hA0) hr1
  have hbig : ∀ d, n₀ ≤ Finsupp.degree d → weightedCoeffValue w r F d < weightedCoeffValue w r F d₁ := by
    intro d hd
    calc weightedCoeffValue w r F d ≤ A * r ^ (Finsupp.degree d) := mul_le_mul' (hA d) le_rfl
      _ ≤ A * r ^ n₀ := mul_le_mul' le_rfl (pow_le_pow_of_le_one zero_le' hr1.le hd)
      _ < weightedCoeffValue w r F d₁ := by rwa [lt_div_iff₀' hA0] at hn₀
  set T : Finset (σ →₀ ℕ) := (Finsupp.finite_of_degree_le (σ := σ) n₀).toFinset with hT
  have hnT : ∀ d, d ∉ T → n₀ ≤ Finsupp.degree d := by
    intro d hd
    rw [hT, Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_le] at hd
    exact hd.le
  have hd₁T : d₁ ∈ T := by
    by_contra h
    exact lt_irrefl _ (hbig d₁ (hnT d₁ h))
  obtain ⟨dm, hdmT, hmax⟩ := T.exists_max_image (weightedCoeffValue w r F) ⟨d₁, hd₁T⟩
  have hglob : ∀ d, weightedCoeffValue w r F d ≤ weightedCoeffValue w r F dm := by
    intro d
    by_cases hd : d ∈ T
    · exact hmax d hd
    · exact ((hbig d (hnT d hd)).trans_le (hmax d₁ hd₁T)).le
  obtain ⟨d', hd'D, hmin⟩ := (T.filter (fun d => weightedCoeffValue w r F d = weightedCoeffValue w r F dm)).exists_min_image (fun d => toLex d)
    ⟨dm, Finset.mem_filter.mpr ⟨hdmT, rfl⟩⟩
  have hd'eq : weightedCoeffValue w r F d' = weightedCoeffValue w r F dm := (Finset.mem_filter.mp hd'D).2
  refine ⟨d', fun d => hd'eq ▸ hglob d, fun d hlt => ?_⟩
  refine lt_of_le_of_ne (hd'eq ▸ hglob d) fun heq => ?_
  have hdT : d ∈ T := by
    by_contra h
    have h2 := (hbig d (hnT d h)).trans_le (hmax d₁ hd₁T)
    rw [heq, hd'eq] at h2
    exact lt_irrefl _ h2
  exact absurd hlt (not_lt.mpr (hmin d (Finset.mem_filter.mpr ⟨hdT, heq.trans hd'eq⟩)))

theorem valuation_coeff_add_mul_eq_mul (r : ℝ≥0) (hr0 : 0 < r) (a b : MvPowerSeries σ K) (d' e' : σ →₀ ℕ)
    (ha1 : ∀ d, weightedCoeffValue w r a d ≤ weightedCoeffValue w r a d') (ha2 : ∀ d, toLex d < toLex d' → weightedCoeffValue w r a d < weightedCoeffValue w r a d')
    (hb1 : ∀ d, weightedCoeffValue w r b d ≤ weightedCoeffValue w r b e') (hb2 : ∀ d, toLex d < toLex e' → weightedCoeffValue w r b d < weightedCoeffValue w r b e')
    (hpa : 0 < weightedCoeffValue w r a d') (hpb : 0 < weightedCoeffValue w r b e') :
    w (coeff (d' + e') (a * b)) = w (coeff d' a) * w (coeff e' b) := by
  classical
  rw [coeff_mul, ← map_mul]
  refine Valuation.map_sum_eq_of_lt w (j := (d', e')) (f := fun p : (σ →₀ ℕ) × (σ →₀ ℕ) => coeff p.1 a * coeff p.2 b)
    (by simp) ?_
  intro p hp
  obtain ⟨hp1, hp2⟩ := Finset.mem_sdiff.mp hp
  have hsum : p.1 + p.2 = d' + e' := by simpa using hp1
  have hne : p ≠ (d', e') := fun h => hp2 (Finset.mem_singleton.mpr h)
  have key : weightedCoeffValue w r a p.1 * weightedCoeffValue w r b p.2 < weightedCoeffValue w r a d' * weightedCoeffValue w r b e' := by
    rcases lt_trichotomy (toLex p.1) (toLex d') with h | h | h
    · exact mul_lt_mul_of_lt_of_le_of_pos (ha2 _ h) (hb1 _) hpb
    · have h1 : p.1 = d' := toLex.injective h
      have h2 : p.2 = e' := by rw [h1] at hsum; exact add_left_cancel hsum
      exact absurd (Prod.ext h1 h2) hne
    · have h3 : toLex p.2 < toLex e' := by
        by_contra hge
        have h4 : toLex d' + toLex e' < toLex p.1 + toLex p.2 := add_lt_add_of_lt_of_le h (not_lt.mp hge)
        have h5 : toLex p.1 + toLex p.2 = toLex d' + toLex e' := congrArg toLex hsum
        rw [h5] at h4
        exact lt_irrefl _ h4
      rw [mul_comm (weightedCoeffValue w r a p.1), mul_comm (weightedCoeffValue w r a d')]
      exact mul_lt_mul_of_lt_of_le_of_pos (hb2 _ h3) (ha1 _) hpa
  have e1 : weightedCoeffValue w r a p.1 * weightedCoeffValue w r b p.2 = w (coeff p.1 a * coeff p.2 b) * r ^ (Finsupp.degree (d' + e')) := by
    rw [← hsum, map_add, pow_add, map_mul]; unfold weightedCoeffValue; ring
  have e2 : weightedCoeffValue w r a d' * weightedCoeffValue w r b e' = w (coeff d' a * coeff e' b) * r ^ (Finsupp.degree (d' + e')) := by
    rw [map_add, pow_add, map_mul]; unfold weightedCoeffValue; ring
  rw [e1, e2] at key
  exact lt_of_mul_lt_mul_right' key

theorem valuation_coeff_mul_valuation_coeff_le_of_linearOrder (a b : MvPowerSeries σ K) (A B C : ℝ≥0) (ha : ∀ d, w (coeff d a) ≤ A) (hb : ∀ d, w (coeff d b) ≤ B)
    (hab : ∀ n, w (coeff n (a * b)) ≤ C) (d e : σ →₀ ℕ) : w (coeff d a) * w (coeff e b) ≤ C := by
  by_contra hlt
  rw [not_le] at hlt
  set x := w (coeff d a) * w (coeff e b) with hx
  have hx0 : 0 < x := lt_of_le_of_lt zero_le' hlt
  set N := Finsupp.degree d + Finsupp.degree e with hN
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ≥0, 0 < r ∧ r < 1 ∧ C < x * r ^ N := by
    have hq : C / x < 1 := (div_lt_one hx0).mpr hlt
    by_cases hN0 : N = 0
    · exact ⟨1 / 2, by norm_num, by norm_num [NNReal.half_lt_self], by rw [hN0, pow_zero, mul_one]; exact hlt⟩
    · obtain ⟨s, hs1, hs2⟩ := exists_between hq
      have hs0 : 0 < s := lt_of_le_of_lt zero_le' hs1
      refine ⟨s ^ ((N : ℝ)⁻¹), NNReal.rpow_pos hs0, NNReal.rpow_lt_one hs2 (by positivity), ?_⟩
      rw [NNReal.rpow_inv_natCast_pow s hN0]
      rwa [div_lt_iff₀' hx0] at hs1
  have hpa0 : 0 < weightedCoeffValue w r a d := mul_pos (pos_iff_ne_zero.mpr (left_ne_zero_of_mul hx0.ne')) (pow_pos hr0 _)
  have hpb0 : 0 < weightedCoeffValue w r b e := mul_pos (pos_iff_ne_zero.mpr (right_ne_zero_of_mul hx0.ne')) (pow_pos hr0 _)
  obtain ⟨d', ha1, ha2⟩ := exists_lexMin_max_weightedCoeffValue w r hr1 a A ha d hpa0
  obtain ⟨e', hb1, hb2⟩ := exists_lexMin_max_weightedCoeffValue w r hr1 b B hb e hpb0
  have hmul := valuation_coeff_add_mul_eq_mul w r hr0 a b d' e' ha1 ha2 hb1 hb2 (hpa0.trans_le (ha1 d)) (hpb0.trans_le (hb1 e))
  have h1 : x * r ^ N = weightedCoeffValue w r a d * weightedCoeffValue w r b e := by rw [hx, hN, pow_add]; unfold weightedCoeffValue; ring
  have h2 : weightedCoeffValue w r a d * weightedCoeffValue w r b e ≤ weightedCoeffValue w r a d' * weightedCoeffValue w r b e' := mul_le_mul' (ha1 d) (hb1 e)
  have h3 : weightedCoeffValue w r a d' * weightedCoeffValue w r b e' ≤ w (coeff d' a) * w (coeff e' b) :=
    mul_le_mul' (mul_le_of_le_one_right' (pow_le_one₀ zero_le' hr1.le)) (mul_le_of_le_one_right' (pow_le_one₀ zero_le' hr1.le))
  have h4 := hab (d' + e')
  rw [hmul] at h4
  exact absurd (hr.trans_le ((h1 ▸ h2).trans (h3.trans h4))) (lt_irrefl _)

end

theorem valuation_coeff_mul_valuation_coeff_le {K : Type*} [Field K] (w : Valuation K ℝ≥0) {σ : Type} [Finite σ] (a b : MvPowerSeries σ K) (A B C : ℝ≥0)
    (ha : ∀ d, w (coeff d a) ≤ A) (hb : ∀ d, w (coeff d b) ≤ B) (hab : ∀ n, w (coeff n (a * b)) ≤ C) (d e : σ →₀ ℕ) :
    w (coeff d a) * w (coeff e b) ≤ C := by
  classical
  letI : LinearOrder σ := linearOrderOfSTO (WellOrderingRel (α := σ))
  exact valuation_coeff_mul_valuation_coeff_le_of_linearOrder w a b A B C ha hb hab d e

end GaussLemmaValuation

open Polynomial
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {n : ℕ}

def MvCoeffsBounded (p : MvPolynomial (Fin n) Ω) (t : ℝ≥0) : Prop := ∀ β, w (p.coeff β) ≤ t
def CoeffsBounded (F : (MvPolynomial (Fin n) Ω)[X]) (t : ℝ≥0) : Prop := ∀ i, MvCoeffsBounded w (F.coeff i) t

variable {w}

theorem MvCoeffsBounded.mono {p : MvPolynomial (Fin n) Ω} {t t' : ℝ≥0} (h : MvCoeffsBounded w p t) (ht : t ≤ t') : MvCoeffsBounded w p t' := fun β => (h β).trans ht
theorem MvCoeffsBounded.zero (t : ℝ≥0) : MvCoeffsBounded w (0 : MvPolynomial (Fin n) Ω) t := fun β => by simp
theorem MvCoeffsBounded.add {p q : MvPolynomial (Fin n) Ω} {t : ℝ≥0} (hp : MvCoeffsBounded w p t) (hq : MvCoeffsBounded w q t) : MvCoeffsBounded w (p + q) t := fun β => by
  rw [MvPolynomial.coeff_add_apply]; exact (w.map_add _ _).trans (max_le (hp β) (hq β))
theorem MvCoeffsBounded.sum {α : Type*} (s : Finset α) {f : α → MvPolynomial (Fin n) Ω} {t : ℝ≥0} (h : ∀ a ∈ s, MvCoeffsBounded w (f a) t) :
    MvCoeffsBounded w (∑ a ∈ s, f a) t := fun β => by
  rw [MvPolynomial.coeff_sum]; exact w.map_sum_le fun a ha => h a ha β
theorem MvCoeffsBounded.mul {p q : MvPolynomial (Fin n) Ω} {t t' : ℝ≥0} (hp : MvCoeffsBounded w p t) (hq : MvCoeffsBounded w q t') : MvCoeffsBounded w (p * q) (t * t') := fun β => by
  classical
  rw [MvPolynomial.coeff_mul]
  exact w.map_sum_le fun a _ => by rw [map_mul]; exact mul_le_mul' (hp _) (hq _)
theorem MvCoeffsBounded.const (c : Ω) : MvCoeffsBounded w (MvPolynomial.C c : MvPolynomial (Fin n) Ω) (w c) := fun β => by
  classical
  rw [MvPolynomial.coeff_C]; split_ifs <;> simp

theorem exists_mvCoeffsBounded (p : MvPolynomial (Fin n) Ω) : ∃ A, MvCoeffsBounded w p A :=
  ⟨p.support.sup fun β => w (p.coeff β), fun β => by
    by_cases h : β ∈ p.support
    · exact Finset.le_sup (f := fun β => w (p.coeff β)) h
    · rw [MvPolynomial.notMem_support_iff.1 h]; simp⟩

theorem valuation_coeff_mul_valuation_coeff_le_of_mvCoeffsBounded (a b : MvPolynomial (Fin n) Ω) (t : ℝ≥0) (h : MvCoeffsBounded w (a * b) t) (d e : Fin n →₀ ℕ) :
    w (a.coeff d) * w (b.coeff e) ≤ t := by
  obtain ⟨A, hA⟩ := exists_mvCoeffsBounded (w := w) a
  obtain ⟨B, hB⟩ := exists_mvCoeffsBounded (w := w) b
  have := GaussLemmaValuation.valuation_coeff_mul_valuation_coeff_le w (a : MvPowerSeries (Fin n) Ω) (b : MvPowerSeries (Fin n) Ω) A B t
    (fun d => by rw [MvPolynomial.coeff_coe]; exact hA d) (fun d => by rw [MvPolynomial.coeff_coe]; exact hB d)
    (fun m => by rw [← MvPolynomial.coe_mul, MvPolynomial.coeff_coe]; exact h m) d e
  simpa only [MvPolynomial.coeff_coe] using this

theorem MvCoeffsBounded.valuation_eval_le {p : MvPolynomial (Fin n) Ω} {t : ℝ≥0} (hp : MvCoeffsBounded w p t) {y : Fin n → Ω} (hy : ∀ j, w (y j) ≤ 1) :
    w (MvPolynomial.eval y p) ≤ t := by
  rw [MvPolynomial.eval_eq']
  refine w.map_sum_le fun d _ => ?_
  rw [map_mul, map_prod]
  refine (mul_le_mul' (hp d) (Finset.prod_le_one' fun j _ => ?_)).trans (mul_one t).le
  rw [map_pow]; exact pow_le_one' (hy j) _

theorem CoeffsBounded.mono {F : (MvPolynomial (Fin n) Ω)[X]} {t t' : ℝ≥0} (h : CoeffsBounded w F t) (ht : t ≤ t') : CoeffsBounded w F t' := fun i => (h i).mono ht
theorem CoeffsBounded.zero (t : ℝ≥0) : CoeffsBounded w (0 : (MvPolynomial (Fin n) Ω)[X]) t := fun i => by rw [coeff_zero]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ResidueMonomialDecomposition.MvCoeffsBounded.zero t
theorem CoeffsBounded.add {F F' : (MvPolynomial (Fin n) Ω)[X]} {t : ℝ≥0} (h : CoeffsBounded w F t) (h' : CoeffsBounded w F' t) : CoeffsBounded w (F + F') t := fun i => by
  rw [coeff_add]; exact (h i).add (h' i)
theorem CoeffsBounded.mul {F F' : (MvPolynomial (Fin n) Ω)[X]} {t t' : ℝ≥0} (h : CoeffsBounded w F t) (h' : CoeffsBounded w F' t') : CoeffsBounded w (F * F') (t * t') := fun i => by
  rw [coeff_mul]; exact MvCoeffsBounded.sum _ fun a _ => (h _).mul (h' _)
theorem CoeffsBounded.C_mul {ρ : MvPolynomial (Fin n) Ω} {F : (MvPolynomial (Fin n) Ω)[X]} {s t : ℝ≥0} (hρ : MvCoeffsBounded w ρ s) (h : CoeffsBounded w F t) :
    CoeffsBounded w (Polynomial.C ρ * F) (s * t) := fun i => by rw [coeff_C_mul]; exact hρ.mul (h i)

theorem CoeffsBounded.of_C_mul {ρ : MvPolynomial (Fin n) Ω} {F : (MvPolynomial (Fin n) Ω)[X]} {t : ℝ≥0} {β₀ : Fin n →₀ ℕ}
    (hρ : w (ρ.coeff β₀) = 1) (h : CoeffsBounded w (Polynomial.C ρ * F) t) : CoeffsBounded w F t := fun i β => by
  have := valuation_coeff_mul_valuation_coeff_le_of_mvCoeffsBounded ρ (F.coeff i) t (by have := h i; rwa [coeff_C_mul] at this) β₀ β
  rwa [hρ, one_mul] at this

def evalField (y : Fin n → Ω) (θ : Ω) : (MvPolynomial (Fin n) Ω)[X] →+* Ω := Polynomial.eval₂RingHom (MvPolynomial.eval y) θ

theorem CoeffsBounded.valuation_evalField_le {F : (MvPolynomial (Fin n) Ω)[X]} {t : ℝ≥0} (h : CoeffsBounded w F t) {y : Fin n → Ω} (hy : ∀ j, w (y j) ≤ 1) {θ : Ω}
    (hθ : w θ ≤ 1) : w (evalField y θ F) ≤ t := by
  change w (Polynomial.eval₂ _ _ F) ≤ t
  rw [Polynomial.eval₂_eq_sum_range]
  refine w.map_sum_le fun i _ => ?_
  rw [map_mul, map_pow]
  exact (mul_le_mul' ((h i).valuation_eval_le hy) (pow_le_one' hθ _)).trans (mul_one t).le

variable (w) in
def maxCoeffNorm (F : (MvPolynomial (Fin n) Ω)[X]) : ℝ≥0 := F.support.sup fun i => (F.coeff i).support.sup fun β => w ((F.coeff i).coeff β)

theorem coeffsBounded_maxCoeffNorm (F : (MvPolynomial (Fin n) Ω)[X]) : CoeffsBounded w F (maxCoeffNorm w F) := fun i β => by
  by_cases hβ : β ∈ (F.coeff i).support
  · have hi : i ∈ F.support := by
      rw [Polynomial.mem_support_iff]; rintro h0; rw [h0] at hβ; simp at hβ
    exact (Finset.le_sup (f := fun β => w ((F.coeff i).coeff β)) hβ).trans
      (Finset.le_sup (f := fun i => (F.coeff i).support.sup fun β => w ((F.coeff i).coeff β)) hi)
  · rw [MvPolynomial.notMem_support_iff.1 hβ]; simp

theorem maxCoeffNorm_le {F : (MvPolynomial (Fin n) Ω)[X]} {t : ℝ≥0} (h : CoeffsBounded w F t) : maxCoeffNorm w F ≤ t :=
  Finset.sup_le fun i _ => Finset.sup_le fun β _ => h i β

theorem exists_coeff_ne_zero_valuation_eq_maxCoeffNorm {F : (MvPolynomial (Fin n) Ω)[X]} (hF : F ≠ 0) :
    ∃ i β, (F.coeff i).coeff β ≠ 0 ∧ w ((F.coeff i).coeff β) = maxCoeffNorm w F := by
  obtain ⟨i, hi, e1⟩ := Finset.exists_mem_eq_sup F.support (Polynomial.nonempty_support_iff.2 hF)
    (fun i => (F.coeff i).support.sup fun β => w ((F.coeff i).coeff β))
  have hi0 : F.coeff i ≠ 0 := Polynomial.mem_support_iff.1 hi
  obtain ⟨β, hβ, e2⟩ := Finset.exists_mem_eq_sup (F.coeff i).support (MvPolynomial.support_nonempty.2 hi0)
    (fun β => w ((F.coeff i).coeff β))
  exact ⟨i, β, MvPolynomial.mem_support_iff.1 hβ, by rw [maxCoeffNorm, e1, e2]⟩

theorem exists_map_subtype_eq_of_coeff_mem (O' : Subring Ω) (p : MvPolynomial (Fin n) Ω) (h : ∀ β, p.coeff β ∈ O') :
    ∃ p₀ : MvPolynomial (Fin n) O', MvPolynomial.map O'.subtype p₀ = p := by
  refine ⟨∑ β ∈ p.support, MvPolynomial.monomial β (⟨p.coeff β, h β⟩ : O'), ?_⟩
  rw [map_sum]
  simp only [MvPolynomial.map_monomial, Subring.subtype_apply]
  exact p.support_sum_monomial_coeff

theorem mem_lifts_of_coeff_mem (O' : Subring Ω) (F : (MvPolynomial (Fin n) Ω)[X]) (h : ∀ i β, (F.coeff i).coeff β ∈ O') :
    F ∈ Polynomial.lifts (MvPolynomial.map (σ := Fin n) O'.subtype) :=
  (Polynomial.lifts_iff_coeff_lifts F).2 fun i => exists_map_subtype_eq_of_coeff_mem O' _ (h i)

theorem coeff_coeff_map_subtype (O' : Subring Ω) (F₀ : (MvPolynomial (Fin n) O')[X]) (i : ℕ) (β : Fin n →₀ ℕ) :
    ((F₀.map (MvPolynomial.map O'.subtype)).coeff i).coeff β = (((F₀.coeff i).coeff β : O') : Ω) := by
  rw [Polynomial.coeff_map, MvPolynomial.coeff_map]; rfl

theorem CoeffsBounded.modByMonic {F G : (MvPolynomial (Fin n) Ω)[X]} {t : ℝ≥0} (hG : G.Monic) (hG1 : CoeffsBounded w G 1) (h : CoeffsBounded w F t) :
    CoeffsBounded w (F %ₘ G) t := by
  by_cases hF : F = 0
  · rw [hF, Polynomial.zero_modByMonic]; exact CoeffsBounded.zero t
  obtain ⟨i, β, hc0, hc⟩ := exists_coeff_ne_zero_valuation_eq_maxCoeffNorm (w := w) hF
  set c := (F.coeff i).coeff β
  have hwc : w c ≠ 0 := (w.ne_zero_iff).2 hc0
  set F₁ := Polynomial.C (MvPolynomial.C c⁻¹) * F
  have hF₁ : CoeffsBounded w F₁ 1 := by
    have := CoeffsBounded.C_mul (MvCoeffsBounded.const (n := n) (w := w) c⁻¹) (coeffsBounded_maxCoeffNorm (w := w) F)
    rwa [← hc, map_inv₀ w c, inv_mul_cancel₀ hwc] at this
  have eF : F = (MvPolynomial.C c : MvPolynomial (Fin n) Ω) • F₁ := by
    rw [Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul, ← MvPolynomial.C_mul, mul_inv_cancel₀ hc0]
    simp
  obtain ⟨F₀, hF₀⟩ := (Polynomial.mem_lifts _).1 (mem_lifts_of_coeff_mem w.integer F₁ fun i β => hF₁ i β)
  obtain ⟨G₀, hG₀, -, hG₀m⟩ := Polynomial.lifts_and_degree_eq_and_monic (mem_lifts_of_coeff_mem w.integer G fun i β => hG1 i β) hG
  have h1 : CoeffsBounded w (F₁ %ₘ G) 1 := by
    rw [← hF₀, ← hG₀, ← Polynomial.map_modByMonic _ hG₀m]
    intro i β
    rw [coeff_coeff_map_subtype]
    exact ((F₀ %ₘ G₀).coeff i).coeff β |>.2
  rw [eF, Polynomial.smul_modByMonic, Polynomial.smul_eq_C_mul]
  have := CoeffsBounded.C_mul (MvCoeffsBounded.const (n := n) (w := w) c) h1
  rw [mul_one, hc] at this
  exact this.mono (maxCoeffNorm_le h)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ResidueMonomialDecomposition
