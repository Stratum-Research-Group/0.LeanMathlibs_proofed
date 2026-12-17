import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ChartSteps
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.HassePartialSums
import Desingularization.LogResolution.AbhyankarInequality.AbhyankarInequality
import Desingularization.LogResolution.ValuationCharts.HenselizationInvariance
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ValuationClosure
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisTheorems
import Desingularization.LogResolution.ValuationCharts.ResidueTranscendence
import Mathlib.RingTheory.Polynomial.GaussNorm
open scoped NNReal
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.GaussNormRoots

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

noncomputable def absoluteValue : AbsoluteValue Ω ℝ where
  toFun a := (w a : ℝ)
  map_mul' a b := by simp [map_mul]
  nonneg' a := NNReal.coe_nonneg _
  eq_zero' a := by simp
  add_le' a b := by
    have h : (w (a + b) : ℝ) ≤ max (w a : ℝ) (w b) := by exact_mod_cast w.map_add a b
    exact h.trans (max_le_add_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))

theorem absoluteValue_apply (a : Ω) : absoluteValue w a = (w a : ℝ) := rfl

theorem isNonarchimedean_absoluteValue : IsNonarchimedean (absoluteValue w) := fun a b => by
  simp only [absoluteValue_apply]; exact_mod_cast w.map_add a b

theorem gaussNorm_X_add_C (a : Ω) (c : ℝ≥0) (hc : 0 < c) :
    Polynomial.gaussNorm (absoluteValue w) (c : ℝ) (X + C a) = ((max (w a) c : ℝ≥0) : ℝ) := by
  apply le_antisymm
  · unfold Polynomial.gaussNorm
    split_ifs with h
    · apply Finset.sup'_le; intro i _
      rcases i with _ | _ | i
      · simp [absoluteValue_apply]
      · simp [absoluteValue_apply]
      · simp [absoluteValue_apply, coeff_X, coeff_C]
    · positivity
  · rw [NNReal.coe_max]
    apply max_le
    · have := (X + C a).le_gaussNorm (absoluteValue w) (NNReal.coe_nonneg c) 0
      simpa [absoluteValue_apply] using this
    · have := (X + C a).le_gaussNorm (absoluteValue w) (NNReal.coe_nonneg c) 1
      simpa [absoluteValue_apply] using this

theorem gaussNorm_prod_X_add_C (c : ℝ≥0) (hc : 0 < c) (t : Ω) (s : Multiset Ω) :
    Polynomial.gaussNorm (absoluteValue w) (c : ℝ) (s.map fun r => X + C (t - r)).prod =
      (((s.map fun r => max (w (t - r)) c).prod : NNReal) : ℝ) := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, NNReal.coe_one]
    rw [← C_1, gaussNorm_C]; simp [absoluteValue_apply]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, gaussNorm_mul (isNonarchimedean_absoluteValue w) (by exact_mod_cast hc), ih, gaussNorm_X_add_C w _ c hc,
      Multiset.map_cons, Multiset.prod_cons, NNReal.coe_mul]

variable [IsAlgClosed Ω]

theorem gaussNorm_taylor_eq_leadingCoeff_mul_prod_roots (c : ℝ≥0) (hc : 0 < c) (t : Ω) (Q : Polynomial Ω) :
    Polynomial.gaussNorm (absoluteValue w) (c : ℝ) (taylor t Q) =
      ((w Q.leadingCoeff * (Q.roots.map fun r => max (w (t - r)) c).prod : NNReal) : ℝ) := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := Q))]
  have hm : ∀ s : Multiset (Polynomial Ω), taylor t s.prod = (s.map (taylor t)).prod :=
    fun s => map_multiset_prod (taylorAlgHom t) s
  rw [taylor_mul, taylor_C, hm, Multiset.map_map]
  have : ((taylor t) ∘ fun a => X - C a) = fun r => X + C (t - r) := by
    funext r; simp [taylor_X, taylor_C, C_sub]; ring
  rw [this, gaussNorm_mul (isNonarchimedean_absoluteValue w) (by exact_mod_cast hc), gaussNorm_C, gaussNorm_prod_X_add_C w c hc, absoluteValue_apply,
    NNReal.coe_mul]

theorem valuation_eval_eq_leadingCoeff_mul_prod_roots (Q : Polynomial Ω) (u : Ω) :
    w (Q.eval u) = w Q.leadingCoeff * (Q.roots.map fun r => w (u - r)).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := Q))]
  rw [eval_mul, eval_C, eval_multiset_prod, map_mul, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  congr 1
  rw [Multiset.map_congr rfl (fun r _ => by simp : ∀ r ∈ Q.roots, ((⇑w ∘ eval u) ∘ fun a => X - C a) r = w (u - r))]

theorem valuation_eval_eq_gaussNorm_of_roots_eq_max (c : ℝ≥0) (hc : 0 < c) (t u : Ω) (Q : Polynomial Ω)
    (hr : ∀ r ∈ Q.roots, w (u - r) = max (w (t - r)) c) :
    (w (Q.eval u) : ℝ) = Polynomial.gaussNorm (absoluteValue w) (c : ℝ) (taylor t Q) := by
  rw [gaussNorm_taylor_eq_leadingCoeff_mul_prod_roots w c hc, valuation_eval_eq_leadingCoeff_mul_prod_roots w]
  rw [Multiset.map_congr rfl hr]

theorem gaussNorm_taylor_le_valuation_eval_of_max_le (c : ℝ≥0) (hc : 0 < c) (t u : Ω) (Q : Polynomial Ω)
    (hr : ∀ r ∈ Q.roots, max (w (t - r)) c ≤ w (u - r)) :
    Polynomial.gaussNorm (absoluteValue w) (c : ℝ) (taylor t Q) ≤ (w (Q.eval u) : ℝ) := by
  rw [gaussNorm_taylor_eq_leadingCoeff_mul_prod_roots w c hc, valuation_eval_eq_leadingCoeff_mul_prod_roots w]
  norm_cast
  gcongr
  exact Multiset.prod_map_le_prod_map _ _ hr

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.GaussNormRoots


open scoped NNReal
open Polynomial


namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.GaussNormRoots

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (E : Subfield Ω)

theorem forall_isIntegral_coeff_iff_mem_lifts (Q : Polynomial Ω) :
    (∀ i, IsIntegral E (Q.coeff i)) ↔ Q ∈ liftsRing (algebraMap (integralClosure E Ω) Ω) := by
  rw [← lifts_iff_liftsRing, lifts_iff_coeff_lifts]
  exact ⟨fun h n => ⟨⟨_, h n⟩, rfl⟩, fun h n => by obtain ⟨a, ha⟩ := h n; rw [← ha]; exact a.2⟩

theorem isIntegral_of_isRoot_of_isIntegral_coeff (Q : Polynomial Ω) (hQ : Q ≠ 0) (hc : ∀ i, IsIntegral E (Q.coeff i)) (r : Ω)
    (hr : Q.eval r = 0) : IsIntegral E r := by
  have hl : Q ∈ lifts (algebraMap (integralClosure E Ω) Ω) :=
    (lifts_iff_coeff_lifts Q).2 fun n => ⟨⟨Q.coeff n, hc n⟩, rfl⟩
  obtain ⟨q, hq⟩ := (mem_lifts Q).1 hl
  have hq0 : q ≠ 0 := by rintro rfl; rw [Polynomial.map_zero] at hq; exact hQ hq.symm
  have hae : aeval r q = 0 := by rw [aeval_def, eval₂_eq_eval_map, hq]; exact hr
  have h1 := isIntegral_leadingCoeff_smul (R := integralClosure E Ω) q r hae
  have h2 : IsIntegral E (q.leadingCoeff • r) := isIntegral_trans _ h1
  have hlc : IsIntegral E ((q.leadingCoeff : integralClosure E Ω) : Ω) := q.leadingCoeff.2
  have hne : ((q.leadingCoeff : integralClosure E Ω) : Ω) ≠ 0 := by
    simpa using (leadingCoeff_ne_zero.2 hq0)
  have : r = ((q.leadingCoeff : integralClosure E Ω) : Ω)⁻¹ * (q.leadingCoeff • r) := by
    rw [Algebra.smul_def, ← mul_assoc,
      show algebraMap (integralClosure E Ω) Ω q.leadingCoeff = ((q.leadingCoeff : integralClosure E Ω) : Ω) from rfl,
      inv_mul_cancel₀ hne, one_mul]
  rw [this]; exact hlc.inv.mul h2

theorem isIntegral_eval_of_isIntegral_coeff (Q : Polynomial Ω) (hc : ∀ i, IsIntegral E (Q.coeff i)) (t : Ω) (ht : IsIntegral E t) :
    IsIntegral E (Q.eval t) := by
  rw [eval_eq_sum_range]
  exact IsIntegral.sum _ fun i _ => (hc i).mul (ht.pow _)

theorem isIntegral_taylor_coeff (Q : Polynomial Ω) (hc : ∀ i, IsIntegral E (Q.coeff i)) (t : Ω) (ht : IsIntegral E t) (n : ℕ) :
    IsIntegral E ((taylor t Q).coeff n) := by
  rw [taylor_coeff]
  refine isIntegral_eval_of_isIntegral_coeff E _ (fun i => ?_) t ht
  rw [hasseDeriv_coeff]
  have h1 : IsIntegral E ((((i + n).choose n : ℕ) : Ω)) := by
    have := isIntegral_algebraMap (R := E) (A := Ω) (x := ((((i + n).choose n : ℕ) : E)))
    simpa using this
  exact h1.mul (hc _)

def IsDivisibleValue (L : Subfield Ω) (g : ℝ≥0) : Prop := ∃ n : ℕ, 0 < n ∧ ∃ c ∈ L, c ≠ 0 ∧ g ^ n = w c

variable {w} {L : Subfield Ω}

theorem isDivisibleValue_mul {a b : ℝ≥0} (ha : IsDivisibleValue w L a) (hb : IsDivisibleValue w L b) : IsDivisibleValue w L (a * b) := by
  obtain ⟨n, hn, c, hc, hc0, hac⟩ := ha
  obtain ⟨m, hm, d, hd, hd0, hbd⟩ := hb
  refine ⟨n * m, Nat.mul_pos hn hm, c ^ m * d ^ n, L.mul_mem (L.pow_mem hc _) (L.pow_mem hd _),
    mul_ne_zero (pow_ne_zero _ hc0) (pow_ne_zero _ hd0), ?_⟩
  rw [mul_pow, map_mul, map_pow, map_pow, ← hac, ← hbd, ← pow_mul, ← pow_mul, mul_comm m n]

theorem isDivisibleValue_inv {a : ℝ≥0} (ha : IsDivisibleValue w L a) : IsDivisibleValue w L a⁻¹ := by
  obtain ⟨n, hn, c, hc, hc0, hac⟩ := ha
  exact ⟨n, hn, c⁻¹, L.inv_mem hc, inv_ne_zero hc0, by rw [inv_pow, hac, map_inv₀]⟩

theorem isDivisibleValue_of_pow {a : ℝ≥0} {m : ℕ} (hm : 0 < m) (ha : IsDivisibleValue w L (a ^ m)) : IsDivisibleValue w L a := by
  obtain ⟨n, hn, c, hc, hc0, hac⟩ := ha
  exact ⟨m * n, Nat.mul_pos hm hn, c, hc, hc0, by rw [pow_mul, hac]⟩

theorem isDivisibleValue_ne_zero {a : ℝ≥0} (ha : IsDivisibleValue w L a) : a ≠ 0 := by
  obtain ⟨n, hn, c, hc, hc0, hac⟩ := ha
  intro h; rw [h, zero_pow hn.ne', eq_comm, map_eq_zero] at hac; exact hc0 hac

theorem isDivisibleValue_of_zpow {a : ℝ≥0} (ha0 : a ≠ 0) {m : ℤ} (hm : m ≠ 0) (ha : IsDivisibleValue w L (a ^ m)) : IsDivisibleValue w L a := by
  rcases Int.natAbs_eq m with h | h
  · rw [h, zpow_natCast] at ha; exact isDivisibleValue_of_pow (Int.natAbs_pos.2 hm) ha
  · rw [h, zpow_neg, zpow_natCast] at ha
    have := isDivisibleValue_inv ha; rw [inv_inv] at this; exact isDivisibleValue_of_pow (Int.natAbs_pos.2 hm) this

theorem exists_ne_valuation_eq_of_sum_eq_zero {ι : Type*} (s : Finset ι) (f : ι → Ω) (hs : ∑ i ∈ s, f i = 0) (i₀ : ι) (hi₀ : i₀ ∈ s)
    (hf : f i₀ ≠ 0) : ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ f i ≠ 0 ∧ w (f i) = w (f j) := by
  classical
  obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun i => w (f i)) ⟨i₀, hi₀⟩
  have hpos : w (f i) ≠ 0 := by
    intro h; have := hmax i₀ hi₀; rw [h] at this
    exact hf ((map_eq_zero w).1 (le_antisymm this zero_le))
  by_contra hno
  push Not at hno
  have hlt : ∀ j ∈ s.erase i, w (f j) < w (f i) := by
    intro j hj
    obtain ⟨hji, hjs⟩ := Finset.mem_erase.1 hj
    exact lt_of_le_of_ne (hmax j hjs) (fun h => hno i hi j hjs (Ne.symm hji) ((_root_.map_ne_zero w).1 hpos) h.symm)
  have hsum : w (∑ j ∈ s.erase i, f j) < w (f i) := w.map_sum_lt hpos hlt
  rw [← Finset.add_sum_erase s f hi] at hs
  have : w (f i + ∑ j ∈ s.erase i, f j) = w (f i) := w.map_add_eq_of_lt_left hsum
  rw [hs, map_zero] at this; exact hpos this.symm

variable (w L)

theorem exists_mem_valuation_eq_of_dense (hd : ∀ e ∈ E, ∀ ε : ℝ≥0, 0 < ε → ∃ g ∈ L, w (e - g) < ε) {e : Ω} (he : e ∈ E) (he0 : e ≠ 0) :
    ∃ g ∈ L, g ≠ 0 ∧ w e = w g := by
  obtain ⟨g, hg, hlt⟩ := hd e he (w e) (by rw [pos_iff_ne_zero, _root_.map_ne_zero]; exact he0)
  have h : w g = w e := by
    have : g = e - (e - g) := by ring
    rw [this, w.map_sub_eq_of_lt_left hlt]
  refine ⟨g, hg, fun h0 => ?_, h.symm⟩
  rw [h0, map_zero, eq_comm, map_eq_zero] at h; exact he0 h

theorem isDivisibleValue_valuation_of_isIntegral (hd : ∀ e ∈ E, ∀ ε : ℝ≥0, 0 < ε → ∃ g ∈ L, w (e - g) < ε) {r : Ω} (hr : IsIntegral E r)
    (hr0 : r ≠ 0) : IsDivisibleValue w L (w r) := by
  set P := minpoly E r
  have hP := minpoly.aeval E r
  rw [aeval_eq_sum_range] at hP
  have h0 : (P.coeff 0 : Ω) ≠ 0 := by
    have := minpoly.coeff_zero_ne_zero hr hr0
    simpa using this
  obtain ⟨i, hi, j, hj, hij, hfi, hfij⟩ := exists_ne_valuation_eq_of_sum_eq_zero (w := w) _ (fun i => P.coeff i • r ^ i) hP 0
    (Finset.mem_range.2 (Nat.succ_pos _)) (by simpa using h0)
  have hfj : P.coeff j • r ^ j ≠ 0 := by
    intro h; rw [h, map_zero, map_eq_zero] at hfij; exact hfi hfij
  simp only [Subfield.smul_def, smul_eq_mul] at hfi hfj hfij
  have hci : (P.coeff i : Ω) ≠ 0 := left_ne_zero_of_mul hfi
  have hcj : (P.coeff j : Ω) ≠ 0 := left_ne_zero_of_mul hfj
  obtain ⟨gi, hgi, hgi0, hwi⟩ := exists_mem_valuation_eq_of_dense w E L hd (P.coeff i).2 hci
  obtain ⟨gj, hgj, hgj0, hwj⟩ := exists_mem_valuation_eq_of_dense w E L hd (P.coeff j).2 hcj
  rw [map_mul, map_mul, map_pow, map_pow, hwi, hwj] at hfij
  have hwr : w r ≠ 0 := (_root_.map_ne_zero w).2 hr0
  rcases lt_or_gt_of_ne hij with h | h
  · refine ⟨j - i, Nat.sub_pos_of_lt h, gi / gj, L.div_mem hgi hgj, div_ne_zero hgi0 hgj0, ?_⟩
    rw [map_div₀, eq_div_iff ((_root_.map_ne_zero w).2 hgj0)]
    have e1 : w r ^ j = w r ^ i * w r ^ (j - i) := by rw [← pow_add, Nat.add_sub_cancel' h.le]
    rw [e1] at hfij
    refine mul_right_cancel₀ (pow_ne_zero i hwr) ?_
    rw [hfij]; ring
  · refine ⟨i - j, Nat.sub_pos_of_lt h, gj / gi, L.div_mem hgj hgi, div_ne_zero hgj0 hgi0, ?_⟩
    rw [map_div₀, eq_div_iff ((_root_.map_ne_zero w).2 hgi0)]
    have e1 : w r ^ i = w r ^ j * w r ^ (i - j) := by rw [← pow_add, Nat.add_sub_cancel' h.le]
    rw [e1] at hfij
    refine mul_right_cancel₀ (pow_ne_zero j hwr) ?_
    rw [← hfij]; ring

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.GaussNormRoots


open scoped NNReal
open Polynomial


namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.GaussNormRoots

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0) (E L : Subfield Ω)

omit [IsAlgClosed Ω] in
theorem isIntegral_of_mem {x : Ω} (h : x ∈ E) : IsIntegral E x := by
  exact isIntegral_algebraMap (R := E) (A := Ω) (x := ⟨x, h⟩)

def InPowerSpan (U y : Ω) : Prop := ∃ n, ∃ cs : ℕ → Ω, (∀ i, cs i ∈ L) ∧ y = ∑ i ∈ Finset.range n, cs i * U ^ i

theorem isDivisibleValue_pow {a : ℝ≥0} (ha : IsDivisibleValue w L a) (k : ℕ) : IsDivisibleValue w L (a ^ k) := by
  induction k with
  | zero => exact ⟨1, one_pos, 1, L.one_mem, one_ne_zero, by simp⟩
  | succ k ih => rw [pow_succ]; exact isDivisibleValue_mul ih ha

variable {w E L}
variable (hLE : ∀ g ∈ L, g ∈ E) (hd : ∀ e ∈ E, ∀ ε : ℝ≥0, 0 < ε → ∃ g ∈ L, w (e - g) < ε)
  {U τ : Ω} (hU1 : w U ≤ 1) (hτ : IsIntegral E τ)
  (hmin : ∀ τ', IsIntegral E τ' → w (U - τ) ≤ w (U - τ'))
  (hUtr : ∀ P : Polynomial Ω, P ≠ 0 → (∀ i, P.coeff i ∈ E) → P.eval U ≠ 0)
include hτ hmin

theorem valuation_sub_sub_eq_max_of_isIntegral (c : Ω) (hc : IsIntegral E c) : w (U - τ - c) = max (w (U - τ)) (w c) := by
  have h1 : w (U - τ) ≤ w (U - τ - c) := by
    have := hmin (τ + c) (hτ.add hc); rwa [show U - (τ + c) = U - τ - c by ring] at this
  refine le_antisymm (w.map_sub _ _) (max_le h1 ?_)
  calc w c = w ((U - τ) - (U - τ - c)) := by ring_nf
    _ ≤ max (w (U - τ)) (w (U - τ - c)) := w.map_sub _ _
    _ = w (U - τ - c) := max_eq_right h1

omit hmin in
theorem minpoly_map_ne_zero_coeff_mem_eval_eq_zero : ((minpoly E τ).map E.subtype) ≠ 0 ∧ (∀ i, ((minpoly E τ).map E.subtype).coeff i ∈ E) ∧
    ((minpoly E τ).map E.subtype).eval τ = 0 := by
  refine ⟨(Polynomial.map_ne_zero_iff E.subtype_injective).2 (minpoly.ne_zero hτ), fun i => ?_, ?_⟩
  · rw [coeff_map]; exact (minpoly E τ |>.coeff i).2
  · have := minpoly.aeval E τ
    rwa [aeval_def, eval₂_eq_eval_map] at this

include hUtr in
theorem sub_root_ne_zero : U - τ ≠ 0 := by
  intro h
  obtain ⟨h1, h2, h3⟩ := minpoly_map_ne_zero_coeff_mem_eval_eq_zero (E := E) hτ
  exact hUtr _ h1 h2 (by rw [show U = τ by linear_combination h]; exact h3)

include hUtr in
theorem valuation_eval_eq_gaussNorm_taylor (Q : Polynomial Ω) (hc : ∀ i, IsIntegral E (Q.coeff i)) :
    (w (Q.eval U) : ℝ) = Polynomial.gaussNorm (absoluteValue w) (w (U - τ) : ℝ) (taylor τ Q) := by
  have hpos : 0 < w (U - τ) := by
    rw [pos_iff_ne_zero, _root_.map_ne_zero]; exact sub_root_ne_zero hτ hmin hUtr
  refine valuation_eval_eq_gaussNorm_of_roots_eq_max w (w (U - τ)) hpos τ U Q fun r hr => ?_
  have hQ : Q ≠ 0 := fun h => by rw [h, roots_zero] at hr; exact Multiset.notMem_zero r hr
  have hri : IsIntegral E r := isIntegral_of_isRoot_of_isIntegral_coeff E Q hQ hc r ((mem_roots hQ).1 hr)
  have := valuation_sub_sub_eq_max_of_isIntegral hτ hmin (r - τ) (hri.sub hτ)
  rw [show U - τ - (r - τ) = U - r by ring] at this
  rw [this, max_comm, Valuation.map_sub_swap w r τ]

include hUtr in
theorem exists_valuation_eval_minpoly_eq_coeff_mul_pow : ∃ i, 1 ≤ i ∧ (taylor τ ((minpoly E τ).map E.subtype)).coeff i ≠ 0 ∧
    w (((minpoly E τ).map E.subtype).eval U) =
      w ((taylor τ ((minpoly E τ).map E.subtype)).coeff i) * w (U - τ) ^ i := by
  obtain ⟨h1, h2, h3⟩ := minpoly_map_ne_zero_coeff_mem_eval_eq_zero (E := E) hτ
  set P := (minpoly E τ).map E.subtype
  have hci : ∀ i, IsIntegral E (P.coeff i) := fun i => isIntegral_of_mem E (h2 i)
  have hg := valuation_eval_eq_gaussNorm_taylor hτ hmin hUtr P hci
  obtain ⟨i, hi⟩ := exists_eq_gaussNorm (absoluteValue w) (w (U - τ) : ℝ) (taylor τ P)
  have hne : (w (P.eval U) : ℝ) ≠ 0 := by
    rw [NNReal.coe_ne_zero, _root_.map_ne_zero]; exact hUtr P h1 h2
  rw [hi, absoluteValue_apply] at hg
  have hi1 : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; rw [taylor_coeff_zero, h3, map_zero] at hg; simp at hg; exact absurd hg (hUtr P h1 h2)
    · exact h
  refine ⟨i, hi1, fun h0 => ?_, ?_⟩
  · rw [h0, map_zero] at hg; simp at hg; exact (hUtr P h1 h2) hg
  · exact_mod_cast hg

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.GaussNormRoots


open scoped NNReal
open Polynomial


namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.GaussNormRoots

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} {E L : Subfield Ω}
variable (hLE : ∀ g ∈ L, g ∈ E) (hd : ∀ e ∈ E, ∀ ε : ℝ≥0, 0 < ε → ∃ g ∈ L, w (e - g) < ε)
  {U τ : Ω} (hU1 : w U ≤ 1) (hτ : IsIntegral E τ)
  (hmin : ∀ τ', IsIntegral E τ' → w (U - τ) ≤ w (U - τ'))
  (hUtr : ∀ P : Polynomial Ω, P ≠ 0 → (∀ i, P.coeff i ∈ E) → P.eval U ≠ 0)

include hd hU1 in
theorem exists_inPowerSpan_valuation_sub_eval_lt (P : Polynomial Ω) (hP : ∀ i, P.coeff i ∈ E) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ y, InPowerSpan L U y ∧ w (y - P.eval U) < ε := by
  choose cs hcs hcε using fun i => hd (P.coeff i) (hP i) ε hε
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), cs i * U ^ i, ⟨_, cs, hcs, rfl⟩, ?_⟩
  rw [eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine w.map_sum_lt hε.ne' fun i _ => ?_
  rw [← sub_mul, map_mul, map_pow, Valuation.map_sub_swap]
  calc w (P.coeff i - cs i) * w U ^ i ≤ w (P.coeff i - cs i) * 1 := by
        gcongr; exact pow_le_one₀ zero_le hU1
    _ < ε := by rw [mul_one]; exact hcε i

include hd hU1 hτ hmin hUtr in
theorem exists_inPowerSpan_valuation_eq_mul_pow : ∃ y, InPowerSpan L U y ∧ ∃ k, 1 ≤ k ∧ ∃ g, IsDivisibleValue w L g ∧ w y = g * w (U - τ) ^ k := by
  obtain ⟨i, hi1, hne, hv⟩ := exists_valuation_eval_minpoly_eq_coeff_mul_pow hτ hmin hUtr
  obtain ⟨h1, h2, h3⟩ := minpoly_map_ne_zero_coeff_mem_eval_eq_zero (E := E) hτ
  set P := (minpoly E τ).map E.subtype
  have hMpos : 0 < w (P.eval U) := by rw [pos_iff_ne_zero, _root_.map_ne_zero]; exact hUtr P h1 h2
  obtain ⟨y, hy, hyl⟩ := exists_inPowerSpan_valuation_sub_eval_lt hd hU1 P h2 _ hMpos
  have hwy : w y = w (P.eval U) := by
    rw [show y = P.eval U + (y - P.eval U) by ring]; exact w.map_add_eq_of_lt_left hyl
  exact ⟨y, hy, i, hi1, _, isDivisibleValue_valuation_of_isIntegral w E L hd (isIntegral_taylor_coeff E P (fun j => isIntegral_of_mem E (h2 j)) τ hτ i) hne,
    by rw [hwy, hv]⟩

include hLE hd hU1 hτ hmin hUtr in
theorem exists_valuation_eq_one_eval_eq_one (hD : IsDivisibleValue w L (w (U - τ))) :
    ∃ y, (∃ z c' e, InPowerSpan L U z ∧ c' ∈ L ∧ c' ≠ 0 ∧ y = z ^ e / c') ∧ w y = 1 ∧
      ∀ Q : Polynomial Ω, (∀ i, Q.coeff i ∈ E) → (∀ i, w (Q.coeff i) ≤ 1) → (∃ j, w (Q.coeff j) = 1) →
        w (Q.eval y) = 1 := by
  obtain ⟨i, hi1, hne, hv⟩ := exists_valuation_eval_minpoly_eq_coeff_mul_pow hτ hmin hUtr
  obtain ⟨h1, h2, h3⟩ := minpoly_map_ne_zero_coeff_mem_eval_eq_zero (E := E) hτ
  set P := (minpoly E τ).map E.subtype
  have hci : ∀ j, IsIntegral E (P.coeff j) := fun j => isIntegral_of_mem E (h2 j)
  have hMpos : 0 < w (P.eval U) := by rw [pos_iff_ne_zero, _root_.map_ne_zero]; exact hUtr P h1 h2
  have hDM : IsDivisibleValue w L (w (P.eval U)) := by
    rw [hv]; exact isDivisibleValue_mul (isDivisibleValue_valuation_of_isIntegral w E L hd (isIntegral_taylor_coeff E P hci τ hτ i) hne) (isDivisibleValue_pow w L hD i)
  obtain ⟨e, he, c', hc', hc'0, hec⟩ := hDM
  obtain ⟨z, hz, hzl⟩ := exists_inPowerSpan_valuation_sub_eval_lt hd hU1 P h2 _ hMpos
  have hwz : w z = w (P.eval U) := by
    rw [show z = P.eval U + (z - P.eval U) by ring]; exact w.map_add_eq_of_lt_left hzl
  have hwc : w c' ≠ 0 := (_root_.map_ne_zero w).2 hc'0
  have hze : w (z ^ e - (P.eval U) ^ e) < w c' := by
    rw [← geom_sum₂_mul, map_mul]
    have hs : w (∑ j ∈ Finset.range e, z ^ j * (P.eval U) ^ (e - 1 - j)) ≤ w (P.eval U) ^ (e - 1) := by
      refine w.map_sum_le fun j hj => ?_
      rw [map_mul, map_pow, map_pow, hwz, ← pow_add]
      have : j + (e - 1 - j) = e - 1 := by have := Finset.mem_range.1 hj; omega
      rw [this]
    calc w (∑ j ∈ Finset.range e, z ^ j * (P.eval U) ^ (e - 1 - j)) * w (z - P.eval U)
        ≤ w (P.eval U) ^ (e - 1) * w (z - P.eval U) := by gcongr
      _ < w (P.eval U) ^ (e - 1) * w (P.eval U) := mul_lt_mul_of_pos_left hzl (pow_pos hMpos _)
      _ = w c' := by rw [← hec, ← pow_succ, Nat.sub_add_cancel he]
  have hF1 : ∀ b, IsIntegral E b → 1 ≤ w (z ^ e / c' - b) := by
    intro b hb
    have hGci : ∀ j, IsIntegral E ((P ^ e - C (b * c')).coeff j) := by
      refine (forall_isIntegral_coeff_iff_mem_lifts E _).2 (sub_mem (pow_mem ((forall_isIntegral_coeff_iff_mem_lifts E P).1 hci) e) ((forall_isIntegral_coeff_iff_mem_lifts E _).1 fun j => ?_))
      rw [coeff_C]; split_ifs
      · exact hb.mul (isIntegral_of_mem E (hLE _ hc'))
      · exact isIntegral_zero
    have hPeci : ∀ j, IsIntegral E ((P ^ e).coeff j) := (forall_isIntegral_coeff_iff_mem_lifts E _).2 (pow_mem ((forall_isIntegral_coeff_iff_mem_lifts E P).1 hci) e)
    have g1 := valuation_eval_eq_gaussNorm_taylor hτ hmin hUtr _ hGci
    have g2 := valuation_eval_eq_gaussNorm_taylor hτ hmin hUtr _ hPeci
    have g3 : Polynomial.gaussNorm (absoluteValue w) (w (U - τ) : ℝ) (taylor τ (P ^ e)) ≤
        Polynomial.gaussNorm (absoluteValue w) (w (U - τ) : ℝ) (taylor τ (P ^ e - C (b * c'))) := by
      rw [(taylor τ).map_sub, taylor_C]
      obtain ⟨j, hj⟩ := exists_eq_gaussNorm (absoluteValue w) (w (U - τ) : ℝ) (taylor τ (P ^ e))
      rw [hj]
      rcases j with _ | j
      · rw [taylor_coeff_zero, eval_pow, h3, zero_pow he.ne', map_zero, zero_mul]
        exact gaussNorm_nonneg _ _ (NNReal.coe_nonneg _)
      · have := (taylor τ (P ^ e) - C (b * c')).le_gaussNorm (absoluteValue w) (NNReal.coe_nonneg (w (U - τ))) (j + 1)
        simpa [coeff_sub, coeff_C] using this
    have key : w c' ≤ w ((P.eval U) ^ e - b * c') := by
      have : (w c' : ℝ) ≤ w ((P.eval U) ^ e - b * c') := by
        have e1 : (P.eval U) ^ e - b * c' = (P ^ e - C (b * c')).eval U := by simp [eval_sub, eval_pow, eval_C]
        have e2 : (P.eval U) ^ e = (P ^ e).eval U := (eval_pow _).symm
        rw [e1, g1, ← hec, ← map_pow, e2, g2]
        exact g3
      exact_mod_cast this
    have key2 : w c' ≤ w (z ^ e - b * c') := by
      rw [show z ^ e - b * c' = ((P.eval U) ^ e - b * c') + (z ^ e - (P.eval U) ^ e) by ring,
        w.map_add_eq_of_lt_left (lt_of_lt_of_le hze key)]
      exact key
    rw [show z ^ e / c' - b = (z ^ e - b * c') / c' by field_simp, map_div₀, le_div_iff₀ (pos_iff_ne_zero.2 hwc),
      one_mul]
    exact key2
  have hy1 : w (z ^ e / c') = 1 := by rw [map_div₀, map_pow, hwz, hec, div_self hwc]
  refine ⟨z ^ e / c', ⟨z, c', e, hz, hc', hc'0, rfl⟩, hy1, fun Q hQE hQ1 ⟨j, hj⟩ => ?_⟩
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hj
  apply le_antisymm
  · rw [eval_eq_sum_range]
    refine w.map_sum_le fun k _ => ?_
    rw [map_mul, map_pow, hy1, one_pow, mul_one]; exact hQ1 k
  · have hg := gaussNorm_taylor_le_valuation_eval_of_max_le w 1 one_pos 0 (z ^ e / c') Q fun r hr => by
      have hri := isIntegral_of_isRoot_of_isIntegral_coeff E Q hQ0 (fun k => isIntegral_of_mem E (hQE k)) r ((mem_roots hQ0).1 hr)
      have hr1 := hF1 r hri
      rw [zero_sub, Valuation.map_neg]
      refine max_le ?_ hr1
      calc w r = w (z ^ e / c' - (z ^ e / c' - r)) := by ring_nf
        _ ≤ max (w (z ^ e / c')) (w (z ^ e / c' - r)) := w.map_sub _ _
        _ = w (z ^ e / c' - r) := by rw [hy1]; exact max_eq_right hr1
    rw [taylor_zero] at hg
    have := Q.le_gaussNorm (absoluteValue w) (c := ((1 : ℝ≥0) : ℝ)) (NNReal.coe_nonneg _) j
    rw [absoluteValue_apply, hj] at this
    have h' : (1 : ℝ) ≤ w (Q.eval (z ^ e / c')) := by simpa using this.trans hg
    exact_mod_cast h'

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.GaussNormRoots


open scoped NNReal IntermediateField
open Polynomial


namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.GaussNormRoots

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} {L : Subfield Ω}

theorem isDivisibleValue_zpow {a : ℝ≥0} (ha : IsDivisibleValue w L a) (m : ℤ) : IsDivisibleValue w L (a ^ m) := by
  rcases Int.natAbs_eq m with h | h
  · rw [h, zpow_natCast]; exact isDivisibleValue_pow w L ha _
  · rw [h, zpow_neg, zpow_natCast]; exact isDivisibleValue_inv (isDivisibleValue_pow w L ha _)

theorem isDivisibleValue_prod {n : ℕ} (f : Fin n → ℝ≥0) (hf : ∀ i, IsDivisibleValue w L (f i)) : IsDivisibleValue w L (∏ i, f i) := by
  classical
  refine Finset.prod_induction _ _ (fun a b ha hb => isDivisibleValue_mul ha hb) ?_ fun i _ => hf i
  exact ⟨1, one_pos, 1, L.one_mem, one_ne_zero, by simp⟩

omit [IsAlgClosed Ω] in
theorem mem_of_inPowerSpan {κ : Subfield Ω} (K : IntermediateField κ Ω) (hL : ∀ g ∈ L, g ∈ K) {U y : Ω} (hU : U ∈ K)
    (h : InPowerSpan L U y) : y ∈ K := by
  obtain ⟨n, cs, hcs, rfl⟩ := h
  exact K.sum_mem fun i _ => K.mul_mem (hL _ (hcs i)) (pow_mem hU _)

omit [IsAlgClosed Ω] in
theorem aeval_finCons_eq_eval_finSuccEquiv {κ : Type u} [Field κ] [Algebra κ Ω] {n : ℕ} (P : MvPolynomial (Fin (n + 1)) κ) (y : Ω)
    (W : Fin n → Ω) :
    MvPolynomial.aeval (Fin.cons y W : Fin (n + 1) → Ω) P =
      Polynomial.eval y (Polynomial.map (MvPolynomial.aeval W).toRingHom (MvPolynomial.finSuccEquiv κ n P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.map_mul, eval_mul, hp]
    congr 1
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · simp [MvPolynomial.finSuccEquiv_X_succ]

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.GaussNormRoots

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.GaussNormRoots

variable (p : ℕ) [Fact p.Prime]

def TranscendentalOverClosure : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ₀ : Subfield Ω) (K₀ : Set Ω) (n₀ r₀ d₀ : ℕ) (ψ : Ω) (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ),
    (∃ F : Subfield Ω, (F : Set Ω) = K₀) →
    ∀ P : Polynomial Ω, P ≠ 0 → (∀ i, P.coeff i ∈ closureSubfield w (σ.l : Set Ω)) → P.eval σ.U ≠ 0

theorem distToAlgebraicNotAttained_of_transcendentalOverClosure (hUC : TranscendentalOverClosure.{u} p) : DistToAlgebraicNotAttained.{u} p := by
  intro Ω _ _ _ w hcomp κ₀ K₀ n₀ r₀ d₀ ψ σ hK0F τ hτ
  by_contra hno
  rw [not_lt] at hno
  set E := closureSubfield w (σ.l : Set Ω)
  set L := σ.l.toSubfield
  have hmin : ∀ τ', IsIntegral E τ' → w (σ.U - τ) ≤ w (σ.U - τ') := fun τ' h' =>
    hno.trans (ciInf_le (OrderBot.bddBelow _) (⟨τ', h'⟩ : {z : Ω // IsIntegral E z}))
  have hLE : ∀ g ∈ L, g ∈ E := fun g hg => by
    apply Subfield.subset_closure
    intro ε hε
    exact ⟨g, hg, by rw [sub_self, map_zero]; exact hε⟩
  have hd : ∀ e ∈ E, ∀ ε : ℝ≥0, 0 < ε → ∃ g ∈ L, w (e - g) < ε := fun e he ε hε =>
    StrassmannPreparation.exists_mem_sub_lt_of_mem_closureSubfield w σ.l he ε hε
  have hU1 : w σ.U ≤ 1 := σ.hU.le
  have hUtr : ∀ P : Polynomial Ω, P ≠ 0 → (∀ i, P.coeff i ∈ E) → P.eval σ.U ≠ 0 :=
    hUC Ω w hcomp κ₀ K₀ n₀ r₀ d₀ ψ σ hK0F
  have hw : Desingularization.LogResolution.Henselization.IsTrivialOn σ.κ Ω w := fun c hc => σ.triv c (fun h => hc (Subtype.ext h))
  haveI hfl : Algebra.EssFiniteType σ.κ σ.l := σ.vff.1
  set K : IntermediateField σ.κ Ω := σ.l ⊔ σ.κ⟮σ.U⟯
  haveI hfK : Algebra.EssFiniteType σ.κ K := Desingularization.LogResolution.LocalUniformizationCharts.HenselizationInvariance.essFiniteType_sup σ.vff.1 σ.U
  have hlK : ∀ g ∈ L, g ∈ K := fun g hg => (le_sup_left : σ.l ≤ K) hg
  have hUK : σ.U ∈ K := (le_sup_right : σ.κ⟮σ.U⟯ ≤ K) (IntermediateField.mem_adjoin_simple_self _ _)
  by_cases hD : IsDivisibleValue w L (w (σ.U - τ))
  · obtain ⟨y, ⟨z, c', e, hz, hc', hc'0, rfl⟩, hy1, hQ⟩ := exists_valuation_eq_one_eval_eq_one hLE hd hU1 hτ hmin hUtr hD
    have hyK : z ^ e / c' ∈ K := K.div_mem (pow_mem (mem_of_inPowerSpan K hlK hUK hz) _) (hlK _ hc')
    have hmem : Desingularization.residueTrdeg σ.κ (Desingularization.restrict w σ.l) ∈ {m | ∃ W : Fin m → σ.l, Desingularization.AlgebraicIndependentResidues σ.κ (Desingularization.restrict w σ.l) W} :=
      Nat.sSup_mem ⟨0, Fin.elim0, Desingularization.LogResolution.Henselization.AbhyankarIndependence.algebraicIndependentResidues_of_fin_zero (Desingularization.LogResolution.Henselization.AbhyankarIndependence.restrict_algebraMap_eq_one hw σ.l) _⟩
        (Desingularization.LogResolution.Henselization.AbhyankarIndependence.bddAbove_card_independent_values_residues hw σ.l).2
    rw [σ.dd] at hmem
    obtain ⟨Ws, hWs⟩ := hmem
    rw [Desingularization.LogResolution.Henselization.AbhyankarIndependence.algebraicIndependentResidues_restrict_iff] at hWs
    let F : Fin (d₀ + 1) → K := Fin.cons ⟨z ^ e / c', hyK⟩ fun i => ⟨(Ws i : Ω), (le_sup_left : σ.l ≤ K) (Ws i).2⟩
    have hF : Desingularization.AlgebraicIndependentResidues σ.κ (Desingularization.restrict w K) F := by
      rw [Desingularization.LogResolution.Henselization.AbhyankarIndependence.algebraicIndependentResidues_restrict_iff]
      intro P hP
      have hcoe : (fun i => ((F i : K) : Ω)) = Fin.cons (z ^ e / c') fun i => (Ws i : Ω) := by
        funext i; refine Fin.cases rfl (fun j => rfl) i
      rw [hcoe, aeval_finCons_eq_eval_finSuccEquiv]
      set Pp := MvPolynomial.finSuccEquiv σ.κ d₀ P
      have hPp : Pp ≠ 0 := fun h => hP ((MvPolynomial.finSuccEquiv σ.κ d₀).injective (by rw [map_zero]; exact h))
      have hco : ∀ j, (Pp.map (MvPolynomial.aeval fun i => (Ws i : Ω)).toRingHom).coeff j =
          ((MvPolynomial.aeval Ws (Pp.coeff j) : σ.l) : Ω) := fun j => by
        rw [coeff_map]; exact Desingularization.LogResolution.Henselization.AbhyankarIndependence.aeval_coe Ws _
      refine hQ _ (fun j => by rw [hco]; exact hLE _ (SetLike.coe_mem _)) (fun j => ?_) ?_
      · by_cases h0 : Pp.coeff j = 0
        · rw [hco, h0, map_zero]; simp
        · have := hWs _ h0; rw [Desingularization.LogResolution.Henselization.AbhyankarIndependence.aeval_coe] at this; rw [hco, this]
      · obtain ⟨j, hj⟩ : ∃ j, Pp.coeff j ≠ 0 := by
          by_contra h; push Not at h; exact hPp (Polynomial.ext fun j => by simp [h j])
        refine ⟨j, ?_⟩
        have := hWs _ hj; rw [Desingularization.LogResolution.Henselization.AbhyankarIndependence.aeval_coe] at this; rw [hco, this]
    have hle := le_csSup (Desingularization.LogResolution.Henselization.AbhyankarIndependence.bddAbove_card_independent_values_residues hw K).2 ⟨F, hF⟩
    have : Desingularization.residueTrdeg σ.κ (Desingularization.restrict w K) = d₀ := σ.ddU
    unfold Desingularization.residueTrdeg at this
    omega
  · obtain ⟨y, hy, k, hk, g, hg, hwy⟩ := exists_inPowerSpan_valuation_eq_mul_pow hd hU1 hτ hmin hUtr
    have hyK : y ∈ K := mem_of_inPowerSpan K hlK hUK hy
    have hmem : Desingularization.rationalRank (Desingularization.restrict w σ.l) ∈ {m | ∃ x : Fin m → σ.l, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w σ.l) x} :=
      Nat.sSup_mem ⟨0, Fin.elim0, Desingularization.LogResolution.Henselization.AbhyankarIndependence.multiplicativelyIndependentValues_of_fin_zero _⟩ (Desingularization.LogResolution.Henselization.AbhyankarIndependence.bddAbove_card_independent_values_residues hw σ.l).1
    rw [σ.rr] at hmem
    obtain ⟨xs, hxs⟩ := hmem
    rw [Desingularization.LogResolution.Henselization.AbhyankarIndependence.multiplicativelyIndependentValues_restrict_iff] at hxs
    have hx0 : w (σ.U - τ) ≠ 0 := (_root_.map_ne_zero w).2 (sub_root_ne_zero hτ hmin hUtr)
    have hy0 : y ≠ 0 := by
      intro h; rw [h, map_zero, eq_comm, mul_eq_zero] at hwy
      rcases hwy with h | h
      · exact isDivisibleValue_ne_zero hg h
      · exact hx0 (pow_eq_zero_iff (by omega) |>.1 h)
    let F : Fin (r₀ + 1) → K := Fin.cons ⟨y, hyK⟩ fun i => ⟨(xs i : Ω), (le_sup_left : σ.l ≤ K) (xs i).2⟩
    have hF : Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w K) F := by
      rw [Desingularization.LogResolution.Henselization.AbhyankarIndependence.multiplicativelyIndependentValues_restrict_iff]
      refine ⟨fun i => Fin.cases (by simpa [F] using hy0) (fun j => by simpa [F] using hxs.1 j) i, fun a ha => ?_⟩
      rw [Fin.prod_univ_succ] at ha
      simp only [F, Fin.cons_zero, Fin.cons_succ] at ha
      have hxD : IsDivisibleValue w L (∏ i : Fin r₀, w (xs i : Ω) ^ a i.succ) :=
        isDivisibleValue_prod _ fun i => isDivisibleValue_zpow ⟨1, one_pos, _, (xs i).2, hxs.1 i, pow_one _⟩ _
      have ha0 : a 0 = 0 := by
        by_contra h0
        have hk0 : ((k : ℤ) * a 0) ≠ 0 := mul_ne_zero (by omega) h0
        apply hD
        refine isDivisibleValue_of_zpow hx0 hk0 ?_
        have e1 : w (σ.U - τ) ^ ((k : ℤ) * a 0) = (g ^ a 0 * ∏ i : Fin r₀, w (xs i : Ω) ^ a i.succ)⁻¹ := by
          rw [hwy, mul_zpow] at ha
          rw [zpow_mul, zpow_natCast]
          apply eq_inv_of_mul_eq_one_left
          rw [← ha]; ring
        rw [e1]; exact isDivisibleValue_inv (isDivisibleValue_mul (isDivisibleValue_zpow hg _) hxD)
      rw [ha0, zpow_zero, one_mul] at ha
      have := hxs.2 (fun i => a i.succ) ha
      funext i; refine Fin.cases ha0 (fun j => congrFun this j) i
    have hle := le_csSup (Desingularization.LogResolution.Henselization.AbhyankarIndependence.bddAbove_card_independent_values_residues hw K).1 ⟨F, hF⟩
    have : Desingularization.rationalRank (Desingularization.restrict w K) = r₀ := σ.rrU
    unfold Desingularization.rationalRank at this
    omega

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel


open scoped NNReal
open Polynomial


namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.GaussNormRoots

variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

theorem exists_pos_lt_mul_pow_lt (c B r : ℝ≥0) (hc : 0 < c) (hr : 0 < r) :
    ∃ δ : ℝ≥0, 0 < δ ∧ δ < r ∧ B * δ ^ p < c * r ^ p := by
  have hBc : 0 < B + c := add_pos_of_nonneg_of_pos zero_le hc
  set s := c / (B + c) / 2
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := by
    have : c / (B + c) ≤ 1 := by rw [div_le_one hBc]; exact le_add_of_nonneg_left zero_le
    calc s = c / (B + c) / 2 := rfl
      _ ≤ 1 / 2 := by gcongr
      _ < 1 := by norm_num
  refine ⟨r * s, mul_pos hr hs0, by simpa using mul_lt_mul_of_pos_left hs1 hr, ?_⟩
  have hsp : s ^ p ≤ s := pow_le_of_le_one zero_le hs1.le hp.out.ne_zero
  have hBs : B * s < c := by
    have h1 : B * (c / (B + c)) ≤ c := by
      rw [← mul_div_assoc, div_le_iff₀ hBc]; nlinarith [(zero_le : (0:ℝ≥0) ≤ B), hc.le]
    calc B * s = B * (c / (B + c)) / 2 := by rw [mul_div_assoc]
      _ ≤ c / 2 := by gcongr
      _ < c := NNReal.half_lt_self hc.ne'
  calc B * (r * s) ^ p = r ^ p * (B * s ^ p) := by ring
    _ ≤ r ^ p * (B * s) := by gcongr
    _ < r ^ p * c := mul_lt_mul_of_pos_left hBs (pow_pos hr _)
    _ = c * r ^ p := mul_comm _ _

theorem le_of_hasPDegree_of_dense (M F : Subfield Ω) (hMF : M ≤ F) (hDenseApprox : ∀ x ∈ F, ∀ ε : ℝ≥0, 0 < ε → ∃ g ∈ M, w (x - g) < ε)
    (hth : ThickLocalUniformization.IsThick p (w.comap M.subtype)) {k n : ℕ} (hM : PBasisAndFrobeniusFiniteness.HasPDegree p M k) (hF : PBasisAndFrobeniusFiniteness.HasPDegree p F n) :
    k ≤ n := by
  classical
  obtain ⟨t, ht⟩ := hM
  obtain ⟨tF, htF⟩ := hF
  let e := Fintype.equivFin (Fin k → Fin p)
  let b : Fin (Fintype.card (Fin k → Fin p)) → M := fun i => PBasisAndFrobeniusFiniteness.pMonomial p t (e.symm i)
  have hind : ThickLocalUniformization.IsPIndependent p b := by
    intro a ha i
    obtain ⟨a0, -, huniq⟩ := ht 0
    have h1 := huniq (fun J => a (e J)) (by
      rw [← ha, ← e.sum_comp]; simp [b])
    have h2 := huniq (fun _ => 0) (by simp [zero_pow hp.out.ne_zero])
    have := congrFun (h1.trans h2.symm) (e.symm i)
    simpa using this
  obtain ⟨c, hc, hbd⟩ := hth _ b hind
  have hli : LinearIndependent (PMonomialSpan.frobeniusImage p F) (fun i => ((b i : M) : Ω)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    choose y hyF hyp using fun j => (PMonomialSpan.mem_frobeniusImage (p := p) (F := F)).1 (g j).2
    suffices hyi : y i = 0 by
      apply Subtype.ext; rw [← hyp i, hyi, zero_pow hp.out.ne_zero]; rfl
    have hg' : ∑ j, ((b j : M) : Ω) * y j ^ p = 0 := by
      rw [← hg]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [PMonomialSpan.subfield_smul_eq_mul, hyp j, mul_comm]
    by_contra hyi
    set B := Finset.univ.sup (fun j => w ((b j : M) : Ω))
    have hr : 0 < w (y i) := by rw [pos_iff_ne_zero, _root_.map_ne_zero]; exact hyi
    obtain ⟨δ, hδ, hδr, hδB⟩ := exists_pos_lt_mul_pow_lt (p := p) c B (w (y i)) hc hr
    choose z hzM hz using fun j => hDenseApprox (y j) (hyF j) δ hδ
    have hzi : w (z i) = w (y i) := by
      rw [show z i = y i + (z i - y i) by ring]
      exact w.map_add_eq_of_lt_left (by rw [Valuation.map_sub_swap]; exact (hz i).trans hδr)
    have hsum : ∑ j, ((b j : M) : Ω) * z j ^ p = ∑ j, ((b j : M) : Ω) * (z j - y j) ^ p := by
      have : ∑ j, ((b j : M) : Ω) * z j ^ p = ∑ j, ((b j : M) : Ω) * z j ^ p - ∑ j, ((b j : M) : Ω) * y j ^ p := by
        rw [hg', sub_zero]
      rw [this, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sub_pow_char, mul_sub]
    have hle : w (∑ j, ((b j : M) : Ω) * z j ^ p) ≤ B * δ ^ p := by
      rw [hsum]
      refine w.map_sum_le fun j _ => ?_
      rw [map_mul, map_pow]
      gcongr
      · exact Finset.le_sup (f := fun j => w ((b j : M) : Ω)) (Finset.mem_univ j)
      · rw [Valuation.map_sub_swap]; exact (hz j).le
    have hb := hbd (fun j => ⟨z j, hzM j⟩) i
    simp only [Valuation.comap_apply, Subfield.coe_subtype] at hb
    push_cast at hb
    rw [hzi] at hb
    exact absurd (hb.trans hle) (not_le.2 hδB)
  have hspan : ∀ i, ((b i : M) : Ω) ∈ Submodule.span (PMonomialSpan.frobeniusImage p F)
      (Set.range fun J : Fin n → Fin p => ((PBasisAndFrobeniusFiniteness.pMonomial p tF J : F) : Ω)) := by
    intro i
    obtain ⟨a, ha, -⟩ := htF ⟨((b i : M) : Ω), hMF (b i).2⟩
    have ha' : ((b i : M) : Ω) = ∑ J, ((PBasisAndFrobeniusFiniteness.pMonomial p tF J : F) : Ω) * ((a J : F) : Ω) ^ p := by
      have := congrArg (fun x : F => (x : Ω)) ha; simpa using this
    rw [ha']
    exact Submodule.sum_mem _ fun J _ => by
      rw [mul_comm]
      exact Submodule.smul_mem _ (⟨((a J : F) : Ω) ^ p, PMonomialSpan.pow_mem_frobeniusImage (a J).2⟩ : PMonomialSpan.frobeniusImage p F)
        (Submodule.subset_span ⟨J, rfl⟩)
  have hcard := (PMonomialSpan.card_le_of_linearIndependent_of_mem_span (PMonomialSpan.frobeniusImage p F) _ _ hli hspan).1
  simp only [Fintype.card_fin, Fintype.card_fun] at hcard
  exact (Nat.pow_le_pow_iff_right hp.out.one_lt).1 hcard

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.GaussNormRoots


open scoped NNReal IntermediateField
open Polynomial


namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

theorem transcendentalOverClosure : TranscendentalOverClosure.{u} p := by
  intro Ω _ _ _ w hcomp κ₀ K₀ n₀ r₀ d₀ ψ σ ⟨K0, hK0⟩ P hP hPc
  set F := PMonomialSpan.valuationClosure w K0
  have hmemF : ∀ x : Ω, (∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ K₀, w (x - c) < ε) → x ∈ F := fun x hx =>
    (PMonomialSpan.mem_valuationClosure w).2 fun ε hε => by
      obtain ⟨c, hc, h⟩ := hx ε hε
      exact ⟨c, by rw [← SetLike.mem_coe, hK0]; exact hc, h⟩
  have hlF : σ.l.toSubfield ≤ F := fun x hx => hmemF x fun ε hε => σ.inF x hx ε hε
  have hUF : σ.U ∈ F := hmemF _ σ.Uin
  have hFc : IsClosedForValuation w (F : Set Ω) := PMonomialSpan.isClosedForValuation_valuationClosure w K0
  set K : IntermediateField σ.κ Ω := σ.l ⊔ σ.κ⟮σ.U⟯
  let FI : IntermediateField σ.κ Ω := F.toIntermediateField fun x => hlF (σ.l.algebraMap_mem x)
  have hKF : K ≤ FI := sup_le (fun x hx => hlF hx) (IntermediateField.adjoin_simple_le_iff.2 hUF)
  let CI : IntermediateField σ.κ Ω := (Subfield.closure ((σ.l.toSubfield : Set Ω) ∪ {σ.U})).toIntermediateField
    fun x => Subfield.subset_closure (Or.inl (σ.l.algebraMap_mem x))
  have hKC : K ≤ CI := sup_le (fun x hx => Subfield.subset_closure (Or.inl hx))
    (IntermediateField.adjoin_simple_le_iff.2 (Subfield.subset_closure (Or.inr rfl)))
  have hFK : ∀ x ∈ F, ∀ ε : ℝ≥0, 0 < ε → ∃ g ∈ K, w (x - g) < ε := by
    intro x hx ε hε
    obtain ⟨c, hc, h1⟩ := (PMonomialSpan.mem_valuationClosure w).1 hx (ε / 2) (half_pos hε)
    have hc' : c ∈ K₀ := by rw [← hK0]; exact hc
    obtain ⟨g, hg, h2⟩ := σ.dense c hc' (ε / 2) (half_pos hε)
    refine ⟨g, hg, ?_⟩
    rw [show x - g = (x - c) + (c - g) by ring]
    exact lt_of_le_of_lt (w.map_add _ _) (max_lt (h1.trans (half_lt_self hε)) (h2.trans (half_lt_self hε)))
  have hfl : Algebra.EssFiniteType σ.κ σ.l := σ.vff.1
  have hfK : Algebra.EssFiniteType σ.κ K := Desingularization.LogResolution.LocalUniformizationCharts.HenselizationInvariance.essFiniteType_sup σ.vff.1 σ.U
  obtain ⟨e, he⟩ := (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.hasUniquePDegreeOfFrobeniusFinite p σ.κ σ.ffin).1
  obtain ⟨d, hd⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_trdeg_eq_nat σ.l
  have hl : PBasisAndFrobeniusFiniteness.HasPDegree p σ.l (e + d) := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.pDegreeAddTrdeg p σ.κ σ.l e d he hd
  have hKd : Algebra.trdeg σ.κ K = (d + 1 : ℕ) := by
    rw [Desingularization.LogResolution.LocalMonomialization.trdeg_sup_adjoin_of_transcendental σ.Utr, hd]; norm_cast
  have hKp : PBasisAndFrobeniusFiniteness.HasPDegree p K (e + (d + 1)) := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.pDegreeAddTrdeg p σ.κ K e (d + 1) he hKd
  obtain ⟨m', -, hm'⟩ := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.pDegreeLeOfDense_of_prime p Ω w hcomp K.toSubfield F (fun x hx => hKF hx) hFc
    (fun x hx ε hε => hFK x hx ε hε) (e + (d + 1)) hKp
  have hle := GaussNormRoots.le_of_hasPDegree_of_dense w K.toSubfield F (fun x hx => hKF hx) (fun x hx ε hε => hFK x hx ε hε)
    σ.thickU hKp hm'
  have hdense : ThickLocalUniformization.InValuationClosure w (F : Set Ω) (Subfield.closure ((σ.l.toSubfield : Set Ω) ∪ {σ.U}) : Set Ω) :=
    fun x hx ε hε => by
      obtain ⟨g, hg, h⟩ := hFK x hx ε hε
      exact ⟨g, hKC hg, h⟩
  exact (Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.pDegreeEqAndTranscendentalOfDense_of_prime p Ω w hcomp σ.l.toSubfield F σ.U m' (e + d) hlF hUF hFc hdense hm' hl
    (by omega)).2 P hP fun i ε hε => StrassmannPreparation.exists_mem_sub_lt_of_mem_closureSubfield w σ.l (hPc i) ε hε

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

theorem distToAlgebraicNotAttained (p : ℕ) [Fact p.Prime] : DistToAlgebraicNotAttained.{u} p := distToAlgebraicNotAttained_of_transcendentalOverClosure p (transcendentalOverClosure p)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
