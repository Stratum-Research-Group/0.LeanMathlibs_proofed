import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ArtinSchreierSolutionBound
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.RootCharts
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.Fibrations
open Filter
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.DecayBounds
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ArtinSchreierSolution

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

def BoundedSet (f : PowerSeries P) (r s : ℝ) : Prop := ∀ n, ‖PowerSeries.coeff n f‖ * r ^ n ≤ s

lemma isIntegral_coeff {f : PowerSeries P} (hf : IntegralityCondition f) (n : ℕ) : ‖PowerSeries.coeff n f‖ ≤ 1 :=
  hf (Finsupp.single () n)

lemma isDecreasing_iff {f : PowerSeries P} {r : ℝ} (hr : 0 ≤ r) :
    IsDecreasing f r ↔ ∀ ε > 0, ∃ N, ∀ n ≥ N, ‖PowerSeries.coeff n f‖ * r ^ n ≤ ε := by
  unfold IsDecreasing
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn => ?_⟩
    have := hN n hn
    rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans this.le
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact (hN n hn).trans_lt (half_lt_self hε)

lemma norm_sum_mul_le {ι : Type*} (s : Finset ι) (t : ι → P) {c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖t i‖ * c ≤ C) : ‖∑ i ∈ s, t i‖ * c ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    calc ‖t a + ∑ i ∈ s, t i‖ * c ≤ max ‖t a‖ ‖∑ i ∈ s, t i‖ * c :=
          mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) hc
      _ = max (‖t a‖ * c) (‖∑ i ∈ s, t i‖ * c) := max_mul_of_nonneg _ _ hc
      _ ≤ C := max_le h1 h2

lemma term_eq (f g : PowerSeries P) {r : ℝ} {n : ℕ} (x : ℕ × ℕ) (hx : x ∈ Finset.HasAntidiagonal.antidiagonal n) :
    ‖PowerSeries.coeff x.1 f * PowerSeries.coeff x.2 g‖ * r ^ n =
      (‖PowerSeries.coeff x.1 f‖ * r ^ x.1) * (‖PowerSeries.coeff x.2 g‖ * r ^ x.2) := by
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [← hx, norm_mul, pow_add]; ring

lemma bound_nonneg {f : PowerSeries P} {r s : ℝ} (hf : BoundedSet f r s) : 0 ≤ s :=
  le_trans (by positivity) (hf 0)

lemma bound_mul {f g : PowerSeries P} {r a b : ℝ} (hr : 0 ≤ r) (hf : BoundedSet f r a) (hg : BoundedSet g r b) :
    BoundedSet (f * g) r (a * b) := by
  intro n
  have ha := bound_nonneg hf
  have hb := bound_nonneg hg
  rw [PowerSeries.coeff_mul]
  refine norm_sum_mul_le _ _ (by positivity) (by positivity) fun x hx => ?_
  rw [term_eq f g x hx]
  exact mul_le_mul (hf _) (hg _) (by positivity) ha

lemma bound_one {r : ℝ} : BoundedSet (1 : PowerSeries P) r 1 := by
  intro n
  rw [PowerSeries.coeff_one]
  split_ifs with h
  · subst h; simp
  · simp

lemma bound_pow {f : PowerSeries P} {r a : ℝ} (hr : 0 ≤ r) (hf : BoundedSet f r a) : ∀ k : ℕ, BoundedSet (f ^ k) r (a ^ k)
  | 0 => by simpa using (bound_one (P := P) (r := r))
  | k + 1 => by rw [pow_succ, pow_succ]; exact bound_mul hr (bound_pow hr hf k) hf

lemma exists_boundedSet_of_isDecreasing {f : PowerSeries P} {r : ℝ} (h : IsDecreasing f r) : ∃ A, BoundedSet f r A := by
  obtain ⟨C, hC⟩ := h.bddAbove_range
  exact ⟨C, fun n => hC ⟨n, rfl⟩⟩

lemma isDecreasing_mul {f g : PowerSeries P} {r : ℝ} (hr : 0 ≤ r) (hf : IsDecreasing f r) (hg : IsDecreasing g r) :
    IsDecreasing (f * g) r := by
  obtain ⟨A, hA⟩ := exists_boundedSet_of_isDecreasing hf
  obtain ⟨B, hB⟩ := exists_boundedSet_of_isDecreasing hg
  have hA0 := bound_nonneg hA
  have hB0 := bound_nonneg hB
  rw [isDecreasing_iff hr] at hf hg ⊢
  intro ε hε
  obtain ⟨N1, hN1⟩ := hf (ε / (B + 1)) (by positivity)
  obtain ⟨N2, hN2⟩ := hg (ε / (A + 1)) (by positivity)
  refine ⟨N1 + N2, fun n hn => ?_⟩
  rw [PowerSeries.coeff_mul]
  refine norm_sum_mul_le _ _ (by positivity) hε.le fun x hx => ?_
  rw [term_eq f g x hx]
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  by_cases h1 : N1 ≤ x.1
  · calc _ ≤ ε / (B + 1) * B := mul_le_mul (hN1 _ h1) (hB _) (by positivity) (by positivity)
      _ ≤ ε := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  · have h2 : N2 ≤ x.2 := by omega
    calc _ ≤ A * (ε / (A + 1)) := mul_le_mul (hA _) (hN2 _ h2) (by positivity) hA0
      _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith

lemma isDecreasing_one {r : ℝ} (hr : 0 ≤ r) : IsDecreasing (1 : PowerSeries P) r := by
  rw [isDecreasing_iff hr]
  intro ε hε
  refine ⟨1, fun n hn => ?_⟩
  rw [PowerSeries.coeff_one, if_neg (by omega)]
  simpa using hε.le

lemma isDecreasing_prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries P) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ s, IsDecreasing (f i) r) : IsDecreasing (∏ i ∈ s, f i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDecreasing_one (P := P) hr
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isDecreasing_mul hr (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma isDecreasing_pow {f : PowerSeries P} {r : ℝ} (hr : 0 ≤ r) (hf : IsDecreasing f r) :
    ∀ k : ℕ, IsDecreasing (f ^ k) r
  | 0 => by simpa using isDecreasing_one (P := P) hr
  | k + 1 => by rw [pow_succ]; exact isDecreasing_mul hr (isDecreasing_pow hr hf k) hf

lemma bound_prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries P) (a : ι → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ s, BoundedSet (f i) r (a i)) : BoundedSet (∏ i ∈ s, f i) r (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bound_one (P := P) (r := r)
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.prod_insert hb]
    exact bound_mul hr (h b (Finset.mem_insert_self b s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma isDecreasing_of_integralityCondition {f : PowerSeries P} (hf : IntegralityCondition f) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    IsDecreasing f r :=
  squeeze_zero (fun n => by positivity) (fun n => by
    calc ‖PowerSeries.coeff n f‖ * r ^ n ≤ 1 * r ^ n :=
          mul_le_mul_of_nonneg_right (isIntegral_coeff hf n) (by positivity)
      _ = r ^ n := one_mul _) (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1)

lemma isDecreasing_map_of_norm_eq {g : P →+* P} (hg : ∀ x, ‖g x‖ = ‖x‖) {f : PowerSeries P} {r : ℝ}
    (h : IsDecreasing f r) : IsDecreasing (PowerSeries.map g f) r := by
  unfold IsDecreasing at *
  simpa only [PowerSeries.coeff_map, hg] using h

theorem gaussNorm_artinSchreier {p : ℕ} [hp : Fact p.Prime] [CharP P p] {c : P} (hc : ‖c‖ < 1) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) {η h : PowerSeries P} (hη : IsDecreasing η r) (hh : IntegralityCondition h)
    (hh0 : PowerSeries.constantCoeff h = 0) (he : η ^ p - PowerSeries.C c * η = h) :
    ∃ s, 0 < s ∧ s < 1 ∧ ∀ n, ‖PowerSeries.coeff n η‖ * r ^ n ≤ s := by
  set a : ℕ → ℝ := fun n => ‖PowerSeries.coeff n η‖ * r ^ n with ha_def
  obtain ⟨N, hN⟩ := (isDecreasing_iff hr).1 hη (1 / 2) (by norm_num)
  have hlt : ∀ n, a n < 1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨n1, hn1⟩ := hcon
    have hn1N : n1 < N := by
      by_contra hh'
      push Not at hh'
      have := hN n1 hh'
      simp only [a] at hn1
      linarith
    obtain ⟨n0, -, hn0⟩ := (Finset.range N).exists_max_image a ⟨n1, Finset.mem_range.2 hn1N⟩
    have hM1 : 1 ≤ a n0 := hn1.trans (hn0 n1 (Finset.mem_range.2 hn1N))
    have hmax : ∀ m, a m ≤ a n0 := fun m => by
      by_cases hm : m < N
      · exact hn0 m (Finset.mem_range.2 hm)
      · push Not at hm
        have := hN m hm
        simp only [a] at this ⊢
        linarith
    set k := n0 * p with hk
    have hcoef : PowerSeries.coeff k h =
        PowerSeries.coeff n0 η ^ p - c * PowerSeries.coeff k η := by
      rw [← he, map_sub, PowerSeries.coeff_C_mul, coeff_pow_char p k η, if_pos (dvd_mul_left p n0),
        hk, Nat.mul_div_cancel n0 hp.out.pos]
    have hX : ‖PowerSeries.coeff n0 η ^ p‖ * r ^ k = a n0 ^ p := by
      simp only [a]; rw [norm_pow, hk, pow_mul, ← mul_pow]
    have hY : ‖c * PowerSeries.coeff k η‖ * r ^ k < ‖PowerSeries.coeff n0 η ^ p‖ * r ^ k := by
      rw [hX, norm_mul, mul_assoc]
      calc ‖c‖ * (‖PowerSeries.coeff k η‖ * r ^ k) ≤ ‖c‖ * a n0 :=
            mul_le_mul_of_nonneg_left (hmax k) (norm_nonneg _)
        _ < a n0 := by nlinarith
        _ ≤ a n0 ^ p := le_self_pow₀ hM1 hp.out.ne_zero
    have hY' := lt_of_mul_lt_mul_right hY (by positivity)
    have hXle : ‖PowerSeries.coeff n0 η ^ p‖ ≤ ‖PowerSeries.coeff k h‖ := by
      rw [hcoef]
      have := IsUltrametricDist.norm_add_le_max (PowerSeries.coeff n0 η ^ p - c * PowerSeries.coeff k η)
        (c * PowerSeries.coeff k η)
      rw [sub_add_cancel] at this
      rcases le_max_iff.1 this with h' | h'
      · exact h'
      · exact absurd h' (not_le.2 hY')
    have hbig : 1 ≤ ‖PowerSeries.coeff k h‖ * r ^ k := by
      calc (1 : ℝ) ≤ a n0 ^ p := one_le_pow₀ hM1
        _ = _ := hX.symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hXle (by positivity)
    rcases Nat.eq_zero_or_pos n0 with h00 | h0pos
    · have hk0 : k = 0 := by rw [hk, h00, zero_mul]
      rw [hk0, PowerSeries.coeff_zero_eq_constantCoeff_apply, hh0] at hbig
      norm_num at hbig
    · have hkpos : k ≠ 0 := by rw [hk]; exact (Nat.mul_pos h0pos hp.out.pos).ne'
      have : ‖PowerSeries.coeff k h‖ * r ^ k ≤ r :=
        calc _ ≤ 1 * r ^ k := mul_le_mul_of_nonneg_right (isIntegral_coeff hh k) (by positivity)
          _ = r ^ k := one_mul _
          _ ≤ r := pow_le_of_le_one hr hr1.le hkpos
      linarith
  obtain ⟨i, -, hi⟩ := (Finset.range (N + 1)).exists_max_image a ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
  refine ⟨max (a i) (1 / 2), lt_max_of_lt_right (by norm_num), max_lt (hlt i) (by norm_num), fun n => ?_⟩
  by_cases hn : n < N + 1
  · exact (hi n (Finset.mem_range.2 hn)).trans (le_max_left _ _)
  · exact (hN n (by omega)).trans (le_max_right _ _)

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.DecayBounds
