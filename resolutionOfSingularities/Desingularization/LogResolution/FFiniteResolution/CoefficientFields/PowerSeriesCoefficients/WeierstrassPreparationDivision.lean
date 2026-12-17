import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.StepListRecords
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialFractionClosure
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ClosedBallIdeal
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ChartRingEquiv
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.HasseDerivationChart
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.KrasnerLemma
open scoped NNReal
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicExpansion

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem valuation_natCast_le_one (n : ℕ) : w (n : Ω) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (w.map_add _ _).trans (max_le ih (by simp))

theorem valuation_le_of_tendsto {x : ℕ → Ω} {s : Ω} {B : ℝ≥0}
    (hs : ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ M, N ≤ M → w (s - x M) < ε) (hB : ∀ M, w (x M) ≤ B) : w s ≤ B := by
  by_contra h
  push Not at h
  obtain ⟨N, hN⟩ := hs (w s) (lt_of_le_of_lt zero_le h)
  have e : s = (s - x N) + x N := by ring
  have h2 := w.map_add (s - x N) (x N)
  rw [← e] at h2
  exact lt_irrefl _ (h2.trans_lt (max_lt (hN N le_rfl) ((hB N).trans_lt h)))

theorem valuation_le_of_valuationHasSum {a : ℕ → Ω} {s : Ω} {B : ℝ≥0} (hs : ValuationHasSum w a s) (hB : ∀ i, w (a i) ≤ B) : w s ≤ B :=
  valuation_le_of_tendsto w hs fun M => w.map_sum_le fun i _ => hB i

theorem valuation_sub_partialSum_le {a : ℕ → Ω} {s : Ω} {B : ℝ≥0} (hs : ValuationHasSum w a s) (M : ℕ) (hB : ∀ i, M ≤ i → w (a i) ≤ B) :
    w (s - ∑ i ∈ Finset.range M, a i) ≤ B := by
  refine valuation_le_of_tendsto w (x := fun N => ∑ i ∈ Finset.Ico M (max M N), a i) ?_ ?_
  · intro ε hε
    obtain ⟨N, hN⟩ := hs ε hε
    refine ⟨max M N, fun K hK => ?_⟩
    have hK' : max M K = K := max_eq_right (le_of_max_le_left hK)
    simp only [hK']
    have e : s - ∑ i ∈ Finset.range M, a i - ∑ i ∈ Finset.Ico M K, a i = s - ∑ i ∈ Finset.range K, a i := by
      rw [← Finset.sum_range_add_sum_Ico a (le_of_max_le_left hK)]; ring
    rw [e]; exact hN K (le_of_max_le_right hK)
  · intro K
    exact w.map_sum_le fun i hi => hB i (Finset.mem_Ico.1 hi).1

theorem valuationHasSum_mul_left {a : ℕ → Ω} {s : Ω} (c : Ω) (hs : ValuationHasSum w a s) : ValuationHasSum w (fun i => c * a i) (c * s) := by
  intro ε hε
  by_cases hc : w c = 0
  · refine ⟨0, fun M _ => ?_⟩
    rw [← Finset.mul_sum, ← mul_sub, map_mul, hc, zero_mul]; exact hε
  · obtain ⟨N, hN⟩ := hs (ε / w c) (div_pos hε (pos_iff_ne_zero.2 hc))
    refine ⟨N, fun M hM => ?_⟩
    rw [← Finset.mul_sum, ← mul_sub, map_mul]
    calc w c * w (s - ∑ j ∈ Finset.range M, a j) < w c * (ε / w c) :=
          mul_lt_mul_of_pos_left (hN M hM) (pos_iff_ne_zero.2 hc)
      _ = ε := mul_div_cancel₀ ε hc

theorem valuationHasSum_congr {a b : ℕ → Ω} {s : Ω} (h : ∀ i, a i = b i) (hs : ValuationHasSum w a s) : ValuationHasSum w b s := by
  have : a = b := funext h
  rwa [← this]

theorem valuationHasSum_triangular_rows {ρ : ℝ≥0} (hρ : ρ < 1) (a : ℕ → ℕ → Ω) (h0 : ∀ i k, i < k → a i k = 0)
    (hb : ∀ i k, w (a i k) ≤ ρ ^ i) (C : ℕ → Ω) (hC : ∀ k, ValuationHasSum w (fun i => a i k) (C k)) {s : Ω}
    (hs : ValuationHasSum w C s) : ValuationHasSum w (fun i => ∑ k ∈ Finset.range (i + 1), a i k) s := by
  intro ε hε
  obtain ⟨N1, h1⟩ := exists_pow_lt_of_lt_one hε hρ
  obtain ⟨N2, h2⟩ := hs ε hε
  refine ⟨max N1 N2, fun M hM => ?_⟩
  have hsq : ∑ i ∈ Finset.range M, ∑ k ∈ Finset.range (i + 1), a i k =
      ∑ k ∈ Finset.range M, ∑ i ∈ Finset.range M, a i k := by
    have : ∀ i ∈ Finset.range M, ∑ k ∈ Finset.range (i + 1), a i k = ∑ k ∈ Finset.range M, a i k := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      rw [← Finset.sum_range_add_sum_Ico _ (show i + 1 ≤ M by omega)]
      rw [Finset.sum_eq_zero (s := Finset.Ico (i + 1) M) (fun k hk => h0 i k (by
        have := (Finset.mem_Ico.1 hk).1; omega)), add_zero]
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
  rw [hsq]
  have e : s - ∑ k ∈ Finset.range M, ∑ i ∈ Finset.range M, a i k =
      (s - ∑ k ∈ Finset.range M, C k) + ∑ k ∈ Finset.range M, (C k - ∑ i ∈ Finset.range M, a i k) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [e]
  refine (w.map_add _ _).trans_lt (max_lt (h2 M (le_of_max_le_right hM)) ?_)
  refine (w.map_sum_le (g := ρ ^ M) fun k _ => valuation_sub_partialSum_le w (hC k) M fun i hi =>
    (hb i k).trans (pow_le_pow_right_of_le_one' hρ.le hi)).trans_lt ?_
  exact (pow_le_pow_right_of_le_one' hρ.le (le_of_max_le_left hM)).trans_lt h1

theorem exists_lt_of_tendsto_zero {a : ℕ → ℝ≥0} (h : Filter.Tendsto a Filter.atTop (nhds 0)) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ N, ∀ n, N ≤ n → a n < ε := by
  have := (tendsto_order.1 h).2 ε hε
  rw [Filter.eventually_atTop] at this
  exact this

end

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (R : Subring Ω)

theorem mem_adicCompletion_of_tendsto (hinj : ∀ k : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ f : R, w (f : Ω) < ε →
      f ∈ (Ideal.span {x : R | w (x : Ω) < 1}) ^ k)
    {f : ℕ → Ω} {x : Ω} (hf : ∀ n, f n ∈ adicCompletion w R)
    (hx : ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n, N ≤ n → w (x - f n) < ε) : x ∈ adicCompletion w R := by
  choose ε hε0 hε using hinj
  let δ : ℕ → ℝ≥0 := fun k => min (min (ε k) (ε (k + 1))) ((1 / 2 : ℝ≥0) ^ k)
  have hδ0 : ∀ k, 0 < δ k := fun k => lt_min (lt_min (hε0 k) (hε0 (k + 1))) (pow_pos (by norm_num) k)
  have hs : ∀ k, ∃ s : R, w (x - s) < δ k := by
    intro k
    obtain ⟨N, hN⟩ := hx (δ k) (hδ0 k)
    obtain ⟨r, -, hrl⟩ := hf N
    obtain ⟨M, hM⟩ := hrl (δ k) (hδ0 k)
    refine ⟨r M, ?_⟩
    have e : x - (r M : Ω) = (x - f N) + (f N - r M) := by ring
    rw [e]; exact (w.map_add _ _).trans_lt (max_lt (hN N le_rfl) (hM M le_rfl))
  choose s hs using hs
  refine ⟨s, fun N => ?_, fun η hη => ?_⟩
  · have hw : w ((s (N + 1) - s N : R) : Ω) < ε (N + 1) := by
      push_cast
      have e : (s (N + 1) : Ω) - s N = (x - s N) - (x - s (N + 1)) := by ring
      rw [e]
      refine (w.map_sub _ _).trans_lt (max_lt ?_ ?_)
      · exact (hs N).trans_le ((min_le_left _ _).trans (min_le_right _ _))
      · exact (hs (N + 1)).trans_le ((min_le_left _ _).trans (min_le_left _ _))
    exact Ideal.pow_le_pow_right (Nat.le_succ N) (hε (N + 1) _ hw)
  · obtain ⟨k0, hk0⟩ := exists_pow_lt_of_lt_one hη (show (1 / 2 : ℝ≥0) < 1 by norm_num)
    refine ⟨k0, fun N hN => ?_⟩
    exact (hs N).trans_le ((min_le_right _ _).trans
      ((pow_le_pow_right_of_le_one' (by norm_num) hN).trans hk0.le))

theorem mem_adicCompletion_of_valuationHasSum (hw : ∀ x : R, w (x : Ω) ≤ 1)
    (hinj : ∀ k : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ f : R, w (f : Ω) < ε →
      f ∈ (Ideal.span {x : R | w (x : Ω) < 1}) ^ k)
    {a : ℕ → Ω} {s : Ω} (ha : ∀ i, a i ∈ adicCompletion w R) (hs : ValuationHasSum w a s) : s ∈ adicCompletion w R :=
  mem_adicCompletion_of_tendsto w R hinj (f := fun M => ∑ i ∈ Finset.range M, a i)
    (fun M => (AdicCompletionMembership.completionSubring w R hw).sum_mem fun i _ => ha i) hs

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicExpansion

open Polynomial

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicExpansion

theorem exists_adicExpansion_of_monic {R : Type*} [CommRing R] [IsDomain R] (G : R[X]) (hG : G.Monic) (hG1 : 1 ≤ G.natDegree) :
    ∀ (n : ℕ) (P : R[X]), P.natDegree = n → P.Monic → ∃ (K : ℕ) (Pk : ℕ → R[X]),
      (∀ k, (Pk k).natDegree < G.natDegree) ∧ (∀ k, K < k → Pk k = 0) ∧ (Pk K).Monic ∧
      P = ∑ k ∈ Finset.range (K + 1), Pk k * G ^ k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P hPn hP
  by_cases hlt : P.natDegree < G.natDegree
  · refine ⟨0, fun k => if k = 0 then P else 0, fun k => ?_, fun k hk => ?_, by simpa using hP, by simp⟩
    · by_cases hk : k = 0
      · simp only [if_pos hk]; exact hlt
      · simp only [if_neg hk, natDegree_zero]; omega
    · simp only [if_neg (Nat.pos_iff_ne_zero.1 hk)]
  · push Not at hlt
    have hG1' : G ≠ 1 := by
      intro h; rw [h, natDegree_one] at hG1; omega
    set Q := P /ₘ G with hQ
    set r := P %ₘ G with hr
    have hPQ : r + G * Q = P := modByMonic_add_div P G
    have hrd : r.natDegree < G.natDegree := natDegree_modByMonic_lt P hG hG1'
    have hrP : r.degree < P.degree := degree_lt_degree (lt_of_lt_of_le hrd hlt)
    have hGQ : (G * Q).Monic := by
      have : G * Q = P - r := by rw [← hPQ]; ring
      rw [this]; exact hP.sub_of_left hrP
    have hQm : Q.Monic := hG.of_mul_monic_left hGQ
    have hQd : Q.natDegree = P.natDegree - G.natDegree := natDegree_divByMonic P hG
    obtain ⟨K', Qk, h1, h2, h3, h4⟩ := ih Q.natDegree (by omega) Q rfl hQm
    refine ⟨K' + 1, fun k => if k = 0 then r else Qk (k - 1), fun k => ?_, fun k hk => ?_, ?_, ?_⟩
    · by_cases hk : k = 0
      · simp only [if_pos hk]; exact hrd
      · simp only [if_neg hk]; exact h1 _
    · simp only [if_neg (show k ≠ 0 by omega)]; exact h2 _ (by omega)
    · simpa using h3
    · rw [Finset.sum_range_succ', ← hPQ, h4, Finset.mul_sum]
      simp only [if_pos, pow_zero, mul_one, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      ring

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicExpansion

open scoped NNReal
open Polynomial

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

def TateWeierstrassPreparation : Prop :=
  ∀ (Ω : Type u) [Field Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (A : Subring Ω), (∀ a ∈ A, w a ≤ 1) → (∀ a ∈ A, w a = 1 → a⁻¹ ∈ A) →
    (∀ (f : ℕ → Ω) (x : Ω), (∀ n, f n ∈ A) →
      (∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n, N ≤ n → w (x - f n) < ε) → x ∈ A) →
    ∀ g : ℕ → Ω, (∀ k, g k ∈ A) → Filter.Tendsto (fun k => w (g k)) Filter.atTop (nhds 0) →
      (∃ k, w (g k) = 1) →
      ∃ (uu : ℕ → Ω) (Pi : Polynomial A), (∀ i, uu i ∈ A) ∧ w (uu 0) = 1 ∧ (∀ i, 1 ≤ i → w (uu i) < 1) ∧
        Filter.Tendsto (fun i => w (uu i)) Filter.atTop (nhds 0) ∧ Pi.Monic ∧
        ∀ z : Ω, w z ≤ 1 → ∃ sU : Ω, ValuationHasSum w (fun i => uu i * z ^ i) sU ∧
          ValuationHasSum w (fun k => g k * z ^ k) (sU * (Pi.map A.subtype).eval z)

variable {p : ℕ} [Fact p.Prime]

theorem weierstrassFrobeniusDivision_of_tateWeierstrassPreparation (hT : TateWeierstrassPreparation.{u}) : WeierstrassFrobeniusDivision.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF σ j a c b S hP hn hRef hcS hbS haS hb0 hb1 hbU hd1 hd2 φ hφ m hm0
    hmono hdiv
  obtain ⟨hL, hN, hprop, hinj0⟩ := chartRingLocalNoetherianAdicFiner p Ω w hc σ.κ σ.l σ.ffin σ.vff σ.thick S
    (chartCoordsArePBasis p Ω w σ.κ σ.l σ.ffin σ.vff S)
  have hw : ∀ x : S.ambientSubring, w (x : Ω) ≤ 1 := fun x => (hprop x).1
  have hinj : ∀ k : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ f : S.ambientSubring, w (f : Ω) < ε →
      f ∈ (Ideal.span {x : S.ambientSubring | w (x : Ω) < 1}) ^ k := by
    intro k
    obtain ⟨ε, hε, h⟩ := hinj0 k
    refine ⟨ε, hε, fun f hf => Ideal.pow_right_mono ?_ k (h f hf)⟩
    intro x hx
    exact Ideal.subset_span ((hprop x).2.1 hx)
  let A := AdicCompletionMembership.completionSubring w S.ambientSubring hw
  have hAle : ∀ y ∈ A, w y ≤ 1 := fun y hy => AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w S.ambientSubring hw hy
  have hunitR : ∀ x : S.ambientSubring, w (x : Ω) = 1 → (x : Ω)⁻¹ ∈ S.ambientSubring := by
    intro x hx
    have hnm : x ∉ IsLocalRing.maximalIdeal S.ambientSubring := fun h => by
      have := (hprop x).2.1 h; rw [hx] at this; exact lt_irrefl _ this
    have hu : IsUnit x := by
      by_contra h; exact hnm ((IsLocalRing.mem_maximalIdeal x).2 (mem_nonunits_iff.2 h))
    obtain ⟨u, rfl⟩ := hu
    have e : ((u : S.ambientSubring) : Ω)⁻¹ = (((u⁻¹ : (S.ambientSubring)ˣ) : S.ambientSubring) : Ω) := by
      symm; apply eq_inv_of_mul_eq_one_left
      rw [← Subring.coe_mul, Units.inv_mul]; rfl
    rw [e]; exact (((u⁻¹ : (S.ambientSubring)ˣ) : S.ambientSubring)).2
  have hAinv : ∀ y ∈ A, w y = 1 → y⁻¹ ∈ A := fun y hy h1 => ClosedBallIdeal.inv_mem_adicCompletion w hunitR hy h1
  have hAcl : ∀ (f : ℕ → Ω) (x : Ω), (∀ n, f n ∈ A) →
      (∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n, N ≤ n → w (x - f n) < ε) → x ∈ A :=
    fun f x hf hx => AdicExpansion.mem_adicCompletion_of_tendsto w S.ambientSubring hinj hf hx
  have hle : σ.ch.ambientSubring ≤ S.ambientSubring := fun x hx => Subalgebra.map_mono hRef.1.1 hx
  have hΨA : ∀ i, σ.Ψ i ∈ A := fun i => ClosedBallIdeal.adicCompletion_mono w hle (σ.hΨ i)
  have hΨ1 : ∀ i, w (σ.Ψ i) ≤ 1 := fun i => hAle _ (hΨA i)
  have hcA : c ∈ A := AdicCompletionMembership.mem_adicCompletion_of_mem w S.ambientSubring hcS
  have hbA : b ∈ A := AdicCompletionMembership.mem_adicCompletion_of_mem w S.ambientSubring hbS
  have hc1 : w c < 1 := by
    have e : c = σ.U - (σ.U - c) := by ring
    rw [e]
    exact (w.map_sub _ _).trans_lt (max_lt σ.hU (hbU ▸ hb1))
  have hρ : max (w c) (w b) < 1 := max_lt hc1 hb1
  have hφb : ∀ k, w (φ k) ≤ w b ^ k := fun k => AdicExpansion.valuation_le_of_valuationHasSum w (hφ k) fun i => by
    have h1 := hΨ1 i
    have h2 := AdicExpansion.valuation_natCast_le_one w (i.choose k)
    have h3 : w c ^ (i - k) ≤ 1 := pow_le_one₀ zero_le hc1.le
    rw [map_mul, map_mul, map_mul, map_pow, map_pow]
    calc w (σ.Ψ i) * w ((i.choose k : ℕ) : Ω) * w c ^ (i - k) * w b ^ k ≤ 1 * 1 * 1 * w b ^ k := by gcongr
      _ = w b ^ k := by ring
  have hφA : φ m ∈ A := AdicExpansion.mem_adicCompletion_of_valuationHasSum w S.ambientSubring hw hinj (fun i =>
    A.mul_mem (A.mul_mem (A.mul_mem (hΨA i) (natCast_mem A _)) (A.pow_mem hcA _)) (A.pow_mem hbA _)) (hφ m)
  let g : ℕ → Ω := fun k => φ k / φ m
  have hgA : ∀ k, g k ∈ A := fun k => by
    obtain ⟨g', hg', he⟩ := hdiv k
    show φ k / φ m ∈ adicCompletion w S.ambientSubring
    rw [he, mul_div_assoc, div_self hm0, mul_one]; exact hg'
  have hgT : Filter.Tendsto (fun k => w (g k)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k => w b ^ k / w (φ m)) Filter.atTop (nhds 0) := by
      have := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hb1).div_const (w (φ m))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun k => zero_le) (fun k => ?_)
    show w (φ k / φ m) ≤ _
    rw [map_div₀]
    exact div_le_div_of_nonneg_right (hφb k) zero_le
  have hg1 : ∃ k, w (g k) = 1 := ⟨m, by simp [g, div_self hm0]⟩
  obtain ⟨uu, PiA, huA, hu0, hu1, huT, hPim, hid⟩ := hT Ω w hc A hAle hAinv hAcl g hgA hgT hg1
  set a' := (a - c ^ p ^ j) / b ^ p ^ j with ha'
  have ha'A : a' ∈ A := AdicCompletionMembership.mem_adicCompletion_of_mem w S.ambientSubring haS
  have hq : p ^ j ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  let GA : Polynomial A := X ^ p ^ j - C ⟨a', ha'A⟩
  have hGm : GA.Monic := monic_X_pow_sub_C _ hq
  have hGd : GA.natDegree = p ^ j := natDegree_X_pow_sub_C _
  obtain ⟨K, PkA, hd, hz, hKm, hsum⟩ :=
    AdicExpansion.exists_adicExpansion_of_monic GA hGm (by rw [hGd]; exact Nat.one_le_iff_ne_zero.2 hq) _ PiA rfl hPim
  refine ⟨φ m, uu, K, fun k => (PkA k).map A.subtype, hφA, hm0, hmono, huA, hu0, hu1, huT, ?_, ?_, ?_,
    hKm.map _, ?_⟩
  · intro k i; rw [coeff_map]; exact ((PkA k).coeff i).2
  · intro k; exact natDegree_map_le.trans_lt (hGd ▸ hd k)
  · intro k hk; simp only [hz k hk, Polynomial.map_zero]
  · intro z hz1
    obtain ⟨sU, hsU, hgz⟩ := hid z hz1
    refine ⟨sU, hsU, ?_⟩
    have hPi : (PiA.map A.subtype).eval z = ∑ k ∈ Finset.range (K + 1),
        ((PkA k).map A.subtype).eval z * (z ^ p ^ j - a') ^ k := by
      conv_lhs => rw [hsum]
      rw [Polynomial.map_sum, eval_finsetSum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [GA, Polynomial.map_mul, Polynomial.map_pow, eval_mul, eval_pow]
    have hC : ∀ k, ValuationHasSum w (fun i => σ.Ψ i * ((i.choose k : ℕ) : Ω) * c ^ (i - k) * b ^ k * z ^ k)
        (φ k * z ^ k) := fun k => by
      have h := AdicExpansion.valuationHasSum_mul_left w (z ^ k) (hφ k)
      rw [mul_comm (z ^ k) (φ k)] at h
      exact AdicExpansion.valuationHasSum_congr w (fun i => by ring) h
    have hS : ValuationHasSum w (fun k => φ k * z ^ k) (φ m * (sU * (PiA.map A.subtype).eval z)) := by
      have h := AdicExpansion.valuationHasSum_mul_left w (φ m) hgz
      exact AdicExpansion.valuationHasSum_congr w (fun k => by simp only [g]; field_simp) h
    have hrow := AdicExpansion.valuationHasSum_triangular_rows w hρ
      (fun i k => σ.Ψ i * ((i.choose k : ℕ) : Ω) * c ^ (i - k) * b ^ k * z ^ k)
      (fun i k hik => by simp [Nat.choose_eq_zero_of_lt hik])
      (fun i k => by
        by_cases hik : k ≤ i
        · have h1 := hΨ1 i
          have h2 := AdicExpansion.valuation_natCast_le_one w (i.choose k)
          have h3 : w z ^ k ≤ 1 := pow_le_one₀ zero_le hz1
          have h4 : w c ^ (i - k) ≤ max (w c) (w b) ^ (i - k) := pow_le_pow_left₀ zero_le (le_max_left _ _) _
          have h5 : w b ^ k ≤ max (w c) (w b) ^ k := pow_le_pow_left₀ zero_le (le_max_right _ _) _
          simp only [map_mul, map_pow]
          calc w (σ.Ψ i) * w ((i.choose k : ℕ) : Ω) * w c ^ (i - k) * w b ^ k * w z ^ k
              ≤ 1 * 1 * max (w c) (w b) ^ (i - k) * max (w c) (w b) ^ k * 1 := by gcongr
            _ = max (w c) (w b) ^ i := by rw [mul_one, one_mul, one_mul, ← pow_add, Nat.sub_add_cancel hik]
        · simp [Nat.choose_eq_zero_of_lt (not_le.1 hik)])
      _ hC hS
    have e : φ m * (sU * (PiA.map A.subtype).eval z) = φ m * sU * ∑ k ∈ Finset.range (K + 1),
        ((PkA k).map A.subtype).eval z * (z ^ p ^ j - a') ^ k := by rw [hPi]; ring
    rw [e] at hrow
    refine AdicExpansion.valuationHasSum_congr w (fun i => ?_) hrow
    show ∑ k ∈ Finset.range (i + 1), σ.Ψ i * ((i.choose k : ℕ) : Ω) * c ^ (i - k) * b ^ k * z ^ k =
      σ.Ψ i * (c + b * z) ^ i
    rw [show c + b * z = b * z + c by ring, add_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open scoped NNReal
open Polynomial

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.WeierstrassPreparation

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicExpansion

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem valuationHasSum_unique {a : ℕ → Ω} {s t : Ω} (hs : ValuationHasSum w a s) (ht : ValuationHasSum w a t) : s = t := by
  by_contra h
  have hpos : 0 < w (s - t) := by
    rw [pos_iff_ne_zero, Valuation.ne_zero_iff]; exact sub_ne_zero.2 h
  obtain ⟨N1, h1⟩ := hs _ hpos
  obtain ⟨N2, h2⟩ := ht _ hpos
  have e : s - t = (s - ∑ j ∈ Finset.range (max N1 N2), a j) - (t - ∑ j ∈ Finset.range (max N1 N2), a j) := by ring
  have := (w.map_sub _ _).trans_lt (max_lt (h1 (max N1 N2) (le_max_left N1 N2)) (h2 (max N1 N2) (le_max_right N1 N2)))
  rw [← e] at this
  exact lt_irrefl _ this

theorem valuationHasSum_add {a b : ℕ → Ω} {s t : Ω} (hs : ValuationHasSum w a s) (ht : ValuationHasSum w b t) :
    ValuationHasSum w (fun n => a n + b n) (s + t) := by
  intro ε hε
  obtain ⟨N1, h1⟩ := hs ε hε
  obtain ⟨N2, h2⟩ := ht ε hε
  refine ⟨max N1 N2, fun M hM => ?_⟩
  have e : s + t - ∑ j ∈ Finset.range M, (a j + b j) =
      (s - ∑ j ∈ Finset.range M, a j) + (t - ∑ j ∈ Finset.range M, b j) := by
    rw [Finset.sum_add_distrib]; ring
  rw [e]
  exact (w.map_add _ _).trans_lt (max_lt (h1 M (le_of_max_le_left hM)) (h2 M (le_of_max_le_right hM)))

theorem valuationHasSum_zero : ValuationHasSum w (fun _ => (0 : Ω)) 0 := fun ε hε => ⟨0, fun M _ => by simpa using hε⟩

theorem valuationHasSum_finsetSum {ι : Type*} (T : Finset ι) (a : ι → ℕ → Ω) (s : ι → Ω) (h : ∀ i ∈ T, ValuationHasSum w (a i) (s i)) :
    ValuationHasSum w (fun n => ∑ i ∈ T, a i n) (∑ i ∈ T, s i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using valuationHasSum_zero w
  | insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    exact valuationHasSum_add w (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem exists_valuationHasSum_of_tendsto_zero (hc : ThickLocalUniformization.IsCompleteValuation w) {a : ℕ → Ω}
    (ha : ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n, N ≤ n → w (a n) < ε) : ∃ s, ValuationHasSum w a s := by
  have hC : ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      w (∑ j ∈ Finset.range m, a j - ∑ j ∈ Finset.range n, a j) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := ha ε hε
    have key : ∀ m n, N ≤ m → m ≤ n →
        w (∑ j ∈ Finset.range n, a j - ∑ j ∈ Finset.range m, a j) < ε := by
      intro m n hm hmn
      rw [← Finset.sum_range_add_sum_Ico _ hmn, add_sub_cancel_left]
      exact w.map_sum_lt hε.ne' fun i hi => hN i (hm.trans (Finset.mem_Ico.1 hi).1)
    refine ⟨N, fun m hm n hn => ?_⟩
    rcases le_total m n with h | h
    · rw [Valuation.map_sub_swap]; exact key m n hm h
    · exact key n m hn h
  obtain ⟨y, hy⟩ := hc _ hC
  refine ⟨y, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hy ε hε
  exact ⟨N, fun M hM => by rw [Valuation.map_sub_swap]; exact hN M hM⟩

theorem valuationHasSum_shift {b : ℕ → Ω} {s : Ω} (hs : ValuationHasSum w b s) (n : ℕ) :
    ValuationHasSum w (fun m => if n ≤ m then b (m - n) else 0) s := by
  induction n with
  | zero => simpa using hs
  | succ n ih =>
    intro ε hε
    obtain ⟨N, hN⟩ := ih ε hε
    refine ⟨N + 1, fun M hM => ?_⟩
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    rw [Finset.sum_range_succ']
    have e : ∑ i ∈ Finset.range M', (if n + 1 ≤ i + 1 then b (i + 1 - (n + 1)) else 0) =
        ∑ i ∈ Finset.range M', (if n ≤ i then b (i - n) else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : n ≤ i
      · rw [if_pos (by omega), if_pos h]; congr 1; omega
      · rw [if_neg (by omega), if_neg h]
    rw [e, if_neg (by omega), add_zero]
    exact hN M' (by omega)

noncomputable def mulPolynomialCoeff (F : ℕ → Ω) (P : Polynomial Ω) (m : ℕ) : Ω :=
  ∑ k ∈ Finset.range (m + 1), P.coeff k * F (m - k)

theorem mulPolynomialCoeff_add_left (F G : ℕ → Ω) (P : Polynomial Ω) (m : ℕ) :
    mulPolynomialCoeff (fun i => F i + G i) P m = mulPolynomialCoeff F P m + mulPolynomialCoeff G P m := by
  simp only [mulPolynomialCoeff, mul_add, Finset.sum_add_distrib]

theorem mulPolynomialCoeff_sub_left (F G : ℕ → Ω) (P : Polynomial Ω) (m : ℕ) :
    mulPolynomialCoeff (fun i => F i - G i) P m = mulPolynomialCoeff F P m - mulPolynomialCoeff G P m := by
  simp only [mulPolynomialCoeff, mul_sub, Finset.sum_sub_distrib]

theorem mulPolynomialCoeff_add_right (F : ℕ → Ω) (P Q : Polynomial Ω) (m : ℕ) :
    mulPolynomialCoeff F (P + Q) m = mulPolynomialCoeff F P m + mulPolynomialCoeff F Q m := by
  simp only [mulPolynomialCoeff, coeff_add, add_mul, Finset.sum_add_distrib]

theorem mulPolynomialCoeff_monomial (F : ℕ → Ω) (n : ℕ) (a : Ω) (m : ℕ) :
    mulPolynomialCoeff F (monomial n a) m = if n ≤ m then a * F (m - n) else 0 := by
  simp only [mulPolynomialCoeff, Polynomial.coeff_monomial_apply]
  by_cases h : n ≤ m
  · rw [if_pos h, Finset.sum_eq_single n]
    · rw [if_pos rfl]
    · intro k _ hk; rw [if_neg (Ne.symm hk), zero_mul]
    · intro hn; exact absurd (Finset.mem_range.2 (by omega)) hn
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [if_neg (by omega), zero_mul]

theorem valuationHasSum_mulPolynomialCoeff_mul_pow {F : ℕ → Ω} {s z : Ω} (hs : ValuationHasSum w (fun i => F i * z ^ i) s) (P : Polynomial Ω) :
    ValuationHasSum w (fun m => mulPolynomialCoeff F P m * z ^ m) (s * P.eval z) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [eval_add, mul_add]
    exact valuationHasSum_congr w (fun m => by rw [mulPolynomialCoeff_add_right, add_mul]) (valuationHasSum_add w hP hQ)
  | monomial n a =>
    have h := valuationHasSum_mul_left w (a * z ^ n) (valuationHasSum_shift w hs n)
    rw [eval_monomial]
    refine valuationHasSum_congr w (fun m => ?_) (by rw [show a * z ^ n * s = s * (a * z ^ n) by ring] at h; exact h)
    rw [mulPolynomialCoeff_monomial]
    by_cases hnm : n ≤ m
    · rw [if_pos hnm, if_pos hnm]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
      rw [Nat.add_sub_cancel_left, pow_add]; ring
    · rw [if_neg hnm, if_neg hnm]; ring

theorem valuation_mulPolynomialCoeff_le {F : ℕ → Ω} {P : Polynomial Ω} {a b : ℝ≥0} (hF : ∀ i, w (F i) ≤ a) (hP : ∀ i, w (P.coeff i) ≤ b)
    (m : ℕ) : w (mulPolynomialCoeff F P m) ≤ b * a :=
  w.map_sum_le fun k _ => by rw [map_mul]; exact mul_le_mul' (hP k) (hF _)

theorem tendsto_zero_mulPolynomialCoeff {F : ℕ → Ω} {P : Polynomial Ω} (hP : ∀ i, w (P.coeff i) ≤ 1)
    (hF : ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n, N ≤ n → w (F n) < ε) :
    ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n, N ≤ n → w (mulPolynomialCoeff F P n) < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := hF ε hε
  refine ⟨N + P.natDegree, fun m hm => w.map_sum_lt hε.ne' fun k _ => ?_⟩
  by_cases hk : k ≤ P.natDegree
  · rw [map_mul]
    exact (mul_le_of_le_one_left zero_le (hP k)).trans_lt (hN _ (by omega))
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, map_zero]; exact hε

theorem mulPolynomialCoeff_mem (A : Subring Ω) {F : ℕ → Ω} {P : Polynomial Ω} (hF : ∀ i, F i ∈ A) (hP : ∀ i, P.coeff i ∈ A)
    (m : ℕ) : mulPolynomialCoeff F P m ∈ A :=
  A.sum_mem fun k _ => A.mul_mem (hP k) (hF _)

theorem mulPolynomialCoeff_indicator_zero (P : Polynomial Ω) (m : ℕ) : mulPolynomialCoeff (fun i => if i = 0 then 1 else 0) P m = P.coeff m := by
  simp only [mulPolynomialCoeff]
  rw [Finset.sum_eq_single m]
  · simp
  · intro k hk hkm
    rw [Finset.mem_range] at hk
    rw [if_neg (by omega), mul_zero]
  · intro h; exact absurd (Finset.self_mem_range_succ m) h

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.WeierstrassPreparation

open scoped NNReal
open Polynomial

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.WeierstrassPreparation

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicExpansion

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem valuationHasSum_single (m : ℕ) (c : Ω) : ValuationHasSum w (fun n => if n = m then c else 0) c := by
  intro ε hε
  refine ⟨m + 1, fun M hM => ?_⟩
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (by omega)), sub_self, map_zero]; exact hε

theorem exists_quotient_remainder_of_monic (hc : ThickLocalUniformization.IsCompleteValuation w) (A : Subring Ω) (hA1 : ∀ a ∈ A, w a ≤ 1)
    (hAcl : ∀ (f : ℕ → Ω) (x : Ω), (∀ n, f n ∈ A) →
      (∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n, N ≤ n → w (x - f n) < ε) → x ∈ A)
    (P : Polynomial A) (hP : P.Monic) (e : ℕ → Ω) (heA : ∀ n, e n ∈ A) (β : ℝ≥0) (heβ : ∀ n, w (e n) ≤ β)
    (hes : ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n, N ≤ n → w (e n) < ε) :
    ∃ (q : ℕ → Ω) (r : Polynomial A), (∀ i, q i ∈ A) ∧ (∀ i, w (q i) ≤ β) ∧
      (∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n, N ≤ n → w (q n) < ε) ∧ r.degree < P.degree ∧
      (∀ i, w ((r.coeff i : A) : Ω) ≤ β) ∧ ∀ m, e m = mulPolynomialCoeff q (P.map A.subtype) m + ((r.coeff m : A) : Ω) := by
  classical
  set D := P.natDegree with hD
  let Q : ℕ → Polynomial A := fun n => X ^ n /ₘ P
  let R : ℕ → Polynomial A := fun n => X ^ n %ₘ P
  have hQR : ∀ n, R n + P * Q n = X ^ n := fun n => modByMonic_add_div _ _
  have hQdeg : ∀ n i, n < i → (Q n).coeff i = 0 := fun n i h =>
    coeff_eq_zero_of_natDegree_lt (by
      show (X ^ n /ₘ P).natDegree < i
      rw [natDegree_divByMonic _ hP, natDegree_X_pow]; omega)
  have hPdeg : P.degree = (D : WithBot ℕ) := degree_eq_natDegree hP.ne_zero
  have hRdeg : ∀ n i, D ≤ i → (R n).coeff i = 0 := fun n i h =>
    coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt _ hP).trans_le (by rw [hPdeg]; exact_mod_cast h))
  have hsm : ∀ c : ℕ → Ω, (∀ n, w (c n) ≤ 1) → ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n, N ≤ n → w (e n * c n) < ε := by
    intro c hc1 ε hε
    obtain ⟨N, hN⟩ := hes ε hε
    exact ⟨N, fun n hn => by rw [map_mul]; exact (mul_le_of_le_one_right zero_le (hc1 n)).trans_lt (hN n hn)⟩
  have hq : ∀ i, ∃ s, ValuationHasSum w (fun n => e n * (((Q n).coeff i : A) : Ω)) s := fun i =>
    exists_valuationHasSum_of_tendsto_zero w hc (hsm _ fun n => hA1 _ ((Q n).coeff i).2)
  have hr : ∀ i, ∃ s, ValuationHasSum w (fun n => e n * (((R n).coeff i : A) : Ω)) s := fun i =>
    exists_valuationHasSum_of_tendsto_zero w hc (hsm _ fun n => hA1 _ ((R n).coeff i).2)
  choose q hq using hq
  choose rc hr using hr
  have hqA : ∀ i, q i ∈ A := fun i => hAcl _ _ (fun M => A.sum_mem fun n _ => A.mul_mem (heA n) ((Q n).coeff i).2) (hq i)
  have hrA : ∀ i, rc i ∈ A := fun i => hAcl _ _ (fun M => A.sum_mem fun n _ => A.mul_mem (heA n) ((R n).coeff i).2) (hr i)
  have hrc0 : ∀ i, D ≤ i → rc i = 0 := fun i hi =>
    valuationHasSum_unique w (hr i) (valuationHasSum_congr w (fun n => by rw [hRdeg n i hi]; simp) (valuationHasSum_zero w))
  let r : Polynomial A := ∑ i ∈ Finset.range D, C (⟨rc i, hrA i⟩ : A) * X ^ i
  have hrco : ∀ m, ((r.coeff m : A) : Ω) = rc m := by
    intro m
    simp only [r, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    by_cases hm : m < D
    · rw [if_pos hm]
    · rw [if_neg hm, hrc0 m (by omega)]; rfl
  refine ⟨q, r, hqA, fun i => ?_, fun ε hε => ?_, ?_, fun i => ?_, fun m => ?_⟩
  · exact valuation_le_of_valuationHasSum w (hq i) fun n => by
      rw [map_mul]; exact (mul_le_of_le_one_right zero_le (hA1 _ ((Q n).coeff i).2)).trans (heβ n)
  · obtain ⟨N, hN⟩ := hes (ε / 2) (half_pos hε)
    refine ⟨N, fun i hi => ?_⟩
    refine lt_of_le_of_lt (valuation_le_of_valuationHasSum w (hq i) (B := ε / 2) fun n => ?_) (NNReal.half_lt_self hε.ne')
    by_cases hni : n < i
    · rw [hQdeg n i hni]; simp
    · rw [map_mul]
      exact (mul_le_of_le_one_right zero_le (hA1 _ ((Q n).coeff i).2)).trans (hN n (by omega)).le
  · rw [hPdeg, degree_lt_iff_coeff_zero]
    intro m hm
    have h := hrco m
    rw [hrc0 m (by exact_mod_cast hm)] at h
    exact Subtype.ext h
  · rw [hrco]
    exact valuation_le_of_valuationHasSum w (hr i) fun n => by
      rw [map_mul]; exact (mul_le_of_le_one_right zero_le (hA1 _ ((R n).coeff i).2)).trans (heβ n)
  · have h1 := valuationHasSum_add w (valuationHasSum_finsetSum w (Finset.range (m + 1))
      (fun k n => ((P.coeff k : A) : Ω) * (e n * (((Q n).coeff (m - k) : A) : Ω)))
      (fun k => ((P.coeff k : A) : Ω) * q (m - k)) fun k _ => valuationHasSum_mul_left w _ (hq (m - k))) (hr m)
    have h2 : ValuationHasSum w (fun n => ∑ k ∈ Finset.range (m + 1),
        ((P.coeff k : A) : Ω) * (e n * (((Q n).coeff (m - k) : A) : Ω)) + e n * (((R n).coeff m : A) : Ω)) (e m) := by
      refine valuationHasSum_congr w (fun n => ?_) (valuationHasSum_single w m (e m))
      have hA : (R n).coeff m + ∑ k ∈ Finset.range (m + 1), P.coeff k * (Q n).coeff (m - k) =
          (X ^ n : Polynomial A).coeff m := by
        rw [← hQR n, coeff_add, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => P.coeff i * (Q n).coeff j)]
      have hAΩ := congrArg (fun x : A => (x : Ω)) hA
      simp only [Subring.coe_add, Subring.coe_mul, AddSubmonoidClass.coe_finsetSum, coeff_X_pow] at hAΩ
      have e2 : ∑ k ∈ Finset.range (m + 1), ((P.coeff k : A) : Ω) * (e n * (((Q n).coeff (m - k) : A) : Ω)) +
          e n * (((R n).coeff m : A) : Ω) =
          e n * ((((R n).coeff m : A) : Ω) + ∑ k ∈ Finset.range (m + 1),
            ((P.coeff k : A) : Ω) * (((Q n).coeff (m - k) : A) : Ω)) := by
        rw [mul_add, Finset.mul_sum]; rw [add_comm]; congr 1
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [e2, hAΩ]
      by_cases hnm : n = m
      · subst hnm; simp
      · rw [if_neg hnm, if_neg (Ne.symm hnm)]; simp
    rw [valuationHasSum_unique w h2 h1, hrco]
    congr 1
    simp only [mulPolynomialCoeff, coeff_map, Subring.coe_subtype]

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.WeierstrassPreparation

open scoped NNReal
open Polynomial

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.WeierstrassPreparation

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicExpansion

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

def ValuationTendstoZero (F : ℕ → Ω) : Prop := ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n, N ≤ n → w (F n) < ε

theorem exists_limit_of_geometric_cauchy (hc : ThickLocalUniformization.IsCompleteValuation w) {δ : ℝ≥0} (hδ : δ < 1) (x : ℕ → Ω)
    (hx : ∀ n, w (x (n + 1) - x n) ≤ δ ^ (n + 1)) : ∃ y, ∀ n, w (y - x n) ≤ δ ^ (n + 1) := by
  have hk : ∀ n k, w (x (n + k) - x n) ≤ δ ^ (n + 1) := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : x (n + (k + 1)) - x n = (x (n + k + 1) - x (n + k)) + (x (n + k) - x n) := by
        rw [← add_assoc]; ring
      rw [e]
      exact (w.map_add _ _).trans (max_le ((hx (n + k)).trans (pow_le_pow_right_of_le_one' hδ.le (by omega))) ih)
  have hmn : ∀ N m, N ≤ m → w (x m - x N) ≤ δ ^ (N + 1) := by
    intro N m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact hk N k
  obtain ⟨y, hy⟩ := hc x (fun ε hε => by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hδ
    refine ⟨N, fun m hm n hn => ?_⟩
    have e : x m - x n = (x m - x N) - (x n - x N) := by ring
    rw [e]
    refine (w.map_sub _ _).trans_lt (max_lt ?_ ?_)
    · exact ((hmn N m hm).trans (pow_le_pow_right_of_le_one' hδ.le (Nat.le_succ N))).trans_lt hN
    · exact ((hmn N n hn).trans (pow_le_pow_right_of_le_one' hδ.le (Nat.le_succ N))).trans_lt hN)
  refine ⟨y, fun n => ?_⟩
  refine valuation_le_of_tendsto w (x := fun M => x (n + M) - x n) (fun ε hε => ?_) (fun M => hk n M)
  obtain ⟨N, hN⟩ := hy ε hε
  refine ⟨N, fun M hM => ?_⟩
  have e : y - x n - (x (n + M) - x n) = -(x (n + M) - y) := by ring
  rw [e, Valuation.map_neg]
  exact hN _ (by omega)

theorem valuation_mulPolynomialCoeff_sub_le {F G : ℕ → Ω} {P Q : Polynomial Ω} {ε : ℝ≥0} (hFG : ∀ i, w (F i - G i) ≤ ε)
    (hPQ : ∀ i, w (P.coeff i - Q.coeff i) ≤ ε) (hF : ∀ i, w (F i) ≤ 1) (hQ : ∀ i, w (Q.coeff i) ≤ 1) (m : ℕ) :
    w (mulPolynomialCoeff F P m - mulPolynomialCoeff G Q m) ≤ ε := by
  simp only [mulPolynomialCoeff, ← Finset.sum_sub_distrib]
  refine w.map_sum_le fun k _ => ?_
  have e : P.coeff k * F (m - k) - Q.coeff k * G (m - k) =
      (P.coeff k - Q.coeff k) * F (m - k) + Q.coeff k * (F (m - k) - G (m - k)) := by ring
  rw [e]
  refine (w.map_add _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
  · exact (mul_le_of_le_one_right zero_le (hF _)).trans (hPQ k)
  · exact (mul_le_of_le_one_left zero_le (hQ k)).trans (hFG _)

def IsPreparationApprox (A : Subring Ω) (f : ℕ → Ω) (δ : ℝ≥0) (D n : ℕ) (x : (ℕ → Ω) × Polynomial A) : Prop :=
  (∀ i, x.1 i ∈ A) ∧ ValuationTendstoZero w x.1 ∧ (∀ i, w (x.1 i - if i = 0 then 1 else 0) ≤ δ) ∧ x.2.Monic ∧
    x.2.natDegree = D ∧ ∀ m, w (f m - mulPolynomialCoeff x.1 (x.2.map A.subtype) m) ≤ δ ^ (n + 1)

theorem exists_isPreparationApprox_succ (hc : ThickLocalUniformization.IsCompleteValuation w) (A : Subring Ω) (hA1 : ∀ a ∈ A, w a ≤ 1)
    (hAcl : ∀ (f : ℕ → Ω) (x : Ω), (∀ n, f n ∈ A) →
      (∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n, N ≤ n → w (x - f n) < ε) → x ∈ A)
    {f : ℕ → Ω} (hfA : ∀ m, f m ∈ A) (hfs : ValuationTendstoZero w f) {δ : ℝ≥0} (hδ : δ < 1) {D n : ℕ}
    {x : (ℕ → Ω) × Polynomial A} (hx : IsPreparationApprox w A f δ D n x) :
    ∃ y, IsPreparationApprox w A f δ D (n + 1) y ∧ (∀ i, w (y.1 i - x.1 i) ≤ δ ^ (n + 1)) ∧
      ∀ i, w (((y.2.coeff i : A) : Ω) - ((x.2.coeff i : A) : Ω)) ≤ δ ^ (n + 1) := by
  obtain ⟨hu, hus, hud, hPm, hPd, he⟩ := hx
  set P' := x.2.map A.subtype with hP'
  have hP'A : ∀ i, P'.coeff i ∈ A := fun i => by rw [hP', coeff_map]; exact (x.2.coeff i).2
  have hP'1 : ∀ i, w (P'.coeff i) ≤ 1 := fun i => hA1 _ (hP'A i)
  have heA : ∀ m, f m - mulPolynomialCoeff x.1 P' m ∈ A := fun m => A.sub_mem (hfA m) (mulPolynomialCoeff_mem A hu hP'A m)
  have hes : ValuationTendstoZero w (fun m => f m - mulPolynomialCoeff x.1 P' m) := by
    intro ε hε
    obtain ⟨N1, h1⟩ := hfs ε hε
    obtain ⟨N2, h2⟩ := tendsto_zero_mulPolynomialCoeff w hP'1 hus ε hε
    exact ⟨max N1 N2, fun m hm => (w.map_sub _ _).trans_lt
      (max_lt (h1 m (le_of_max_le_left hm)) (h2 m (le_of_max_le_right hm)))⟩
  obtain ⟨q, r, hqA, hqβ, hqs, hrdeg, hrβ, hid⟩ :=
    exists_quotient_remainder_of_monic w hc A hA1 hAcl x.2 hPm _ heA (δ ^ (n + 1)) he hes
  have hδn : δ ^ (n + 1) ≤ δ := pow_le_of_le_one zero_le hδ.le (Nat.succ_ne_zero n)
  set r' := r.map A.subtype with hr'
  have hr'c : ∀ i, r'.coeff i = ((r.coeff i : A) : Ω) := fun i => by rw [hr', coeff_map]; rfl
  refine ⟨(fun i => x.1 i + q i, x.2 + r), ⟨fun i => A.add_mem (hu i) (hqA i), ?_, fun i => ?_,
    hPm.add_of_left hrdeg, (natDegree_add_eq_left_of_degree_lt hrdeg).trans hPd, fun m => ?_⟩,
    fun i => ?_, fun i => ?_⟩
  · intro ε hε
    obtain ⟨N1, h1⟩ := hus ε hε
    obtain ⟨N2, h2⟩ := hqs ε hε
    exact ⟨max N1 N2, fun m hm => (w.map_add _ _).trans_lt
      (max_lt (h1 m (le_of_max_le_left hm)) (h2 m (le_of_max_le_right hm)))⟩
  · have e : x.1 i + q i - (if i = 0 then (1 : Ω) else 0) = (x.1 i - if i = 0 then 1 else 0) + q i := by ring
    show w (x.1 i + q i - if i = 0 then 1 else 0) ≤ δ
    rw [e]; exact (w.map_add _ _).trans (max_le (hud i) ((hqβ i).trans hδn))
  · show w (f m - mulPolynomialCoeff (fun i => x.1 i + q i) ((x.2 + r).map A.subtype) m) ≤ δ ^ (n + 1 + 1)
    rw [Polynomial.map_add, ← hP', ← hr']
    have h1 := mulPolynomialCoeff_add_right (fun i => x.1 i + q i) P' r' m
    have h2 := mulPolynomialCoeff_add_left x.1 q P' m
    have h3 := mulPolynomialCoeff_add_left x.1 q r' m
    have h4 := mulPolynomialCoeff_add_left (fun i => x.1 i - if i = 0 then (1 : Ω) else 0) q r' m
    have h5 := mulPolynomialCoeff_sub_left x.1 (fun i => if i = 0 then (1 : Ω) else 0) r' m
    have h6 := mulPolynomialCoeff_indicator_zero r' m
    have h7 := hid m
    rw [hr'c] at h6
    have key : f m - mulPolynomialCoeff (fun i => x.1 i + q i) (P' + r') m =
        -(mulPolynomialCoeff (fun i => x.1 i - (if i = 0 then (1 : Ω) else 0) + q i) r' m) := by
      rw [h1, h2, h3, h4, h5, h6]; linear_combination h7
    rw [key, Valuation.map_neg, pow_succ]
    refine valuation_mulPolynomialCoeff_le w (fun i => ?_) (fun i => by rw [hr'c]; exact hrβ i) m
    exact (w.map_add _ _).trans (max_le (hud i) ((hqβ i).trans hδn))
  · show w (x.1 i + q i - x.1 i) ≤ _
    rw [add_sub_cancel_left]; exact hqβ i
  · show w ((((x.2 + r).coeff i : A) : Ω) - ((x.2.coeff i : A) : Ω)) ≤ _
    rw [coeff_add, Subring.coe_add, add_sub_cancel_left]; exact hrβ i

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.WeierstrassPreparation

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.WeierstrassPreparation

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

noncomputable def monicOfCoeffs {A : Subring Ω} (D : ℕ) (a : ℕ → A) : Polynomial A :=
  X ^ D + ∑ k ∈ Finset.range D, C (a k) * X ^ k

theorem degree_sum_monomial_lt {A : Subring Ω} (D : ℕ) (a : ℕ → A) :
    (∑ k ∈ Finset.range D, C (a k) * X ^ k).degree < (D : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [finsetSum_coeff]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [coeff_C_mul_X_pow, if_neg]
  have := Finset.mem_range.1 hk; omega

theorem monicOfCoeffs_monic {A : Subring Ω} (D : ℕ) (a : ℕ → A) : (monicOfCoeffs D a).Monic := monic_X_pow_add (degree_sum_monomial_lt D a)

theorem monicOfCoeffs_natDegree {A : Subring Ω} (D : ℕ) (a : ℕ → A) : (monicOfCoeffs D a).natDegree = D := by
  unfold monicOfCoeffs
  rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_monomial_lt D a), natDegree_X_pow]

theorem monicOfCoeffs_coeff {A : Subring Ω} (D : ℕ) (a : ℕ → A) (m : ℕ) :
    (monicOfCoeffs D a).coeff m = if m < D then a m else if m = D then 1 else 0 := by
  unfold monicOfCoeffs
  rw [coeff_add, finsetSum_coeff, coeff_X_pow]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  by_cases h1 : m < D
  · rw [if_pos (Finset.mem_range.2 h1), if_pos h1, if_neg (by omega), zero_add]
  · rw [if_neg (fun h => h1 (Finset.mem_range.1 h)), if_neg h1, add_zero]

theorem eq_zero_of_valuation_lt_of_pos {x : Ω} (h : ∀ ε : ℝ≥0, 0 < ε → w x < ε) : x = 0 := by
  by_contra hx
  have hpos : 0 < w x := by rw [pos_iff_ne_zero, Valuation.ne_zero_iff]; exact hx
  exact lt_irrefl _ (h _ hpos)

theorem exists_monic_weierstrassPreparation (hc : ThickLocalUniformization.IsCompleteValuation w) (A : Subring Ω) (hA1 : ∀ a ∈ A, w a ≤ 1)
    (hAcl : ∀ (f : ℕ → Ω) (x : Ω), (∀ n, f n ∈ A) →
      (∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n, N ≤ n → w (x - f n) < ε) → x ∈ A)
    (f : ℕ → Ω) (hfA : ∀ k, f k ∈ A) (hfs : ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n, N ≤ n → w (f n) < ε)
    (D : ℕ) (hfD : f D = 1) (δ : ℝ≥0) (hδ : δ < 1) (hfδ : ∀ k, D < k → w (f k) ≤ δ) :
    ∃ (u : ℕ → Ω) (Pi : Polynomial A), (∀ i, u i ∈ A) ∧ (∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n, N ≤ n → w (u n) < ε) ∧
      (∀ i, w (u i - if i = 0 then 1 else 0) ≤ δ) ∧ Pi.Monic ∧ ∀ m, f m = mulPolynomialCoeff u (Pi.map A.subtype) m := by
  classical
  let x0 : (ℕ → Ω) × Polynomial A := (fun i => if i = 0 then 1 else 0, monicOfCoeffs D (fun k => ⟨f k, hfA k⟩))
  have hx0 : IsPreparationApprox w A f δ D 0 x0 := by
    refine ⟨fun i => ?_, fun ε hε => ⟨1, fun n hn => ?_⟩, fun i => by simp [x0], monicOfCoeffs_monic _ _,
      monicOfCoeffs_natDegree _ _, fun m => ?_⟩
    · show (if i = 0 then (1 : Ω) else 0) ∈ A
      split_ifs
      · exact A.one_mem
      · exact A.zero_mem
    · show w (if n = 0 then (1 : Ω) else 0) < ε
      rw [if_neg (by omega), map_zero]; exact hε
    · show w (f m - mulPolynomialCoeff (fun i => if i = 0 then (1 : Ω) else 0) ((monicOfCoeffs D fun k => ⟨f k, hfA k⟩).map A.subtype) m)
        ≤ δ ^ (0 + 1)
      rw [mulPolynomialCoeff_indicator_zero, coeff_map, monicOfCoeffs_coeff, zero_add, pow_one]
      by_cases h1 : m < D
      · rw [if_pos h1]; simp
      · rw [if_neg h1]
        by_cases h2 : m = D
        · rw [if_pos h2, h2, hfD]; simp
        · rw [if_neg h2]; simpa using hfδ m (by omega)
  have hstep := fun n (x : (ℕ → Ω) × Polynomial A) (hx : IsPreparationApprox w A f δ D n x) =>
    exists_isPreparationApprox_succ w hc A hA1 hAcl hfA hfs hδ hx
  choose S hS1 hS2 hS3 using hstep
  let seq : ∀ n, {x : (ℕ → Ω) × Polynomial A // IsPreparationApprox w A f δ D n x} := fun n =>
    Nat.rec (motive := fun n => {x : (ℕ → Ω) × Polynomial A // IsPreparationApprox w A f δ D n x}) ⟨x0, hx0⟩
      (fun n y => ⟨S n y.1 y.2, hS1 n y.1 y.2⟩) n
  have hseq : ∀ n, (seq (n + 1)).1 = S n (seq n).1 (seq n).2 := fun n => rfl
  have hincU : ∀ n i, w ((seq (n + 1)).1.1 i - (seq n).1.1 i) ≤ δ ^ (n + 1) := by
    intro n i; rw [hseq]; exact hS2 n _ _ i
  have hincP : ∀ n i, w ((((seq (n + 1)).1.2.coeff i : A) : Ω) - (((seq n).1.2.coeff i : A) : Ω)) ≤ δ ^ (n + 1) := by
    intro n i; rw [hseq]; exact hS3 n _ _ i
  have hU := fun i => exists_limit_of_geometric_cauchy w hc hδ (fun n => (seq n).1.1 i) (hincU · i)
  choose u hu using hU
  have hPl := fun i => exists_limit_of_geometric_cauchy w hc hδ (fun n => (((seq n).1.2.coeff i : A) : Ω)) (hincP · i)
  choose c hcl using hPl
  have hrate : ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n, N ≤ n → δ ^ (n + 1) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hδ
    exact ⟨N, fun n hn => (pow_le_pow_right_of_le_one' hδ.le (by omega)).trans_lt hN⟩
  have hmemlim : ∀ (x : ℕ → Ω) (y : Ω), (∀ n, x n ∈ A) → (∀ n, w (y - x n) ≤ δ ^ (n + 1)) → y ∈ A := by
    intro x y hx hy
    refine hAcl x y hx fun ε hε => ?_
    obtain ⟨N, hN⟩ := hrate ε hε
    exact ⟨N, fun n hn => (hy n).trans_lt (hN n hn)⟩
  have huA : ∀ i, u i ∈ A := fun i => hmemlim _ _ (fun n => (seq n).2.1 i) (hu i)
  have hcA : ∀ i, c i ∈ A := fun i => hmemlim _ _ (fun n => ((seq n).1.2.coeff i).2) (hcl i)
  let Pl : Polynomial A := monicOfCoeffs D (fun k => ⟨c k, hcA k⟩)
  have hPlc : ∀ n i, w ((((seq n).1.2.coeff i : A) : Ω) - ((Pl.coeff i : A) : Ω)) ≤ δ ^ (n + 1) := by
    intro n i
    obtain ⟨-, -, -, hm, hd, -⟩ := (seq n).2
    show w ((((seq n).1.2.coeff i : A) : Ω) - (((monicOfCoeffs D fun k => ⟨c k, hcA k⟩).coeff i : A) : Ω)) ≤ _
    rw [monicOfCoeffs_coeff]
    by_cases h1 : i < D
    · rw [if_pos h1, Valuation.map_sub_swap]; exact hcl i n
    · rw [if_neg h1]
      by_cases h2 : i = D
      · rw [if_pos h2, h2]
        generalize (seq n).1.2 = P at hm hd ⊢
        rw [← hd, hm.coeff_natDegree]; simp
      · rw [if_neg h2, coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  refine ⟨u, Pl, huA, fun ε hε => ?_, fun i => ?_, monicOfCoeffs_monic _ _, fun m => ?_⟩
  · obtain ⟨n, hn⟩ := hrate ε hε
    obtain ⟨N, hN⟩ := (seq n).2.2.1 ε hε
    refine ⟨N, fun k hk => ?_⟩
    have e : u k = (u k - (seq n).1.1 k) + (seq n).1.1 k := by ring
    rw [e]
    exact (w.map_add _ _).trans_lt (max_lt ((hu k n).trans_lt (hn n le_rfl)) (hN k hk))
  · have e : u i - (if i = 0 then (1 : Ω) else 0) = (u i - (seq 0).1.1 i) + ((seq 0).1.1 i - if i = 0 then 1 else 0) := by
      ring
    rw [e]
    refine (w.map_add _ _).trans (max_le ((hu i 0).trans (by rw [zero_add, pow_one])) ((seq 0).2.2.2.1 i))
  · refine sub_eq_zero.1 (eq_zero_of_valuation_lt_of_pos w fun ε hε => ?_)
    obtain ⟨n, hn⟩ := hrate ε hε
    refine lt_of_le_of_lt ?_ (hn n le_rfl)
    have e : f m - mulPolynomialCoeff u (Pl.map A.subtype) m = (f m - mulPolynomialCoeff (seq n).1.1 ((seq n).1.2.map A.subtype) m) +
        (mulPolynomialCoeff (seq n).1.1 ((seq n).1.2.map A.subtype) m - mulPolynomialCoeff u (Pl.map A.subtype) m) := by ring
    rw [e]
    refine (w.map_add _ _).trans (max_le ((seq n).2.2.2.2.2.2 m) ?_)
    refine valuation_mulPolynomialCoeff_sub_le w (fun i => by rw [Valuation.map_sub_swap]; exact hu i n) (fun i => by
      rw [coeff_map, coeff_map]; exact hPlc n i) (fun i => hA1 _ ((seq n).2.1 i)) (fun i => by
      rw [coeff_map]; exact hA1 _ (Pl.coeff i).2) m

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.WeierstrassPreparation

open scoped NNReal
open Polynomial

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.WeierstrassPreparation Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicExpansion

theorem tate_weierstrass_preparation : TateWeierstrassPreparation.{u} := by
  intro Ω _ w hc A hA1 hAinv hAcl g hgA hgT hg1
  have hgs : ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n, N ≤ n → w (g n) < ε := fun ε hε => exists_lt_of_tendsto_zero hgT hε
  obtain ⟨N1, hN1⟩ := hgs 1 one_pos
  obtain ⟨k0, hk0⟩ := hg1
  have hk0N : k0 < N1 := by
    by_contra h; have := hN1 k0 (by omega); rw [hk0] at this; exact lt_irrefl _ this
  classical
  let S := (Finset.range N1).filter (fun k => w (g k) = 1)
  have hSne : S.Nonempty := ⟨k0, Finset.mem_filter.2 ⟨Finset.mem_range.2 hk0N, hk0⟩⟩
  set D := S.max' hSne with hD
  have hDS : D ∈ S := S.max'_mem hSne
  have hwD : w (g D) = 1 := (Finset.mem_filter.1 hDS).2
  have hgD0 : g D ≠ 0 := fun h => by rw [h, map_zero] at hwD; exact zero_ne_one hwD
  have hgt : ∀ k, D < k → w (g k) < 1 := by
    intro k hk
    by_cases hkN : k < N1
    · refine lt_of_le_of_ne (hA1 _ (hgA k)) fun h => ?_
      have : k ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 hkN, h⟩
      have := S.le_max' k this
      omega
    · exact hN1 k (by omega)
  obtain ⟨N2, hN2⟩ := hgs (1 / 2) (by norm_num)
  let T := (Finset.range N2).filter (fun k => D < k)
  let δ : ℝ≥0 := max (1 / 2) (T.sup fun k => w (g k))
  have hδ : δ < 1 := max_lt (by norm_num) ((Finset.sup_lt_iff zero_lt_one).2 fun k hk =>
    hgt k (Finset.mem_filter.1 hk).2)
  have hgδ : ∀ k, D < k → w (g k) ≤ δ := by
    intro k hk
    by_cases hkN : k < N2
    · exact (Finset.le_sup (f := fun k => w (g k)) (Finset.mem_filter.2 ⟨Finset.mem_range.2 hkN, hk⟩)).trans
        (le_max_right _ _)
    · exact (hN2 k (by omega)).le.trans (le_max_left _ _)
  have hgDi : (g D)⁻¹ ∈ A := hAinv _ (hgA D) hwD
  have hwDi : w ((g D)⁻¹) = 1 := by rw [map_inv₀, hwD, inv_one]
  let f : ℕ → Ω := fun k => (g D)⁻¹ * g k
  have hwf : ∀ k, w (f k) = w (g k) := fun k => by simp only [f]; rw [map_mul, hwDi, one_mul]
  obtain ⟨u, Pi, huA, hus, huδ, hPim, hfu⟩ := exists_monic_weierstrassPreparation w hc A hA1 hAcl f (fun k => A.mul_mem hgDi (hgA k))
    (fun ε hε => (hgs ε hε).imp fun N h n hn => by rw [hwf]; exact h n hn) D (inv_mul_cancel₀ hgD0) δ hδ
    (fun k hk => by rw [hwf]; exact hgδ k hk)
  have hu0 : w (u 0) = 1 := by
    have h := huδ 0
    simp only [if_pos rfl] at h
    have e : u 0 = 1 + (u 0 - 1) := by ring
    rw [e]; exact Valuation.map_one_add_of_lt w (h.trans_lt hδ)
  refine ⟨fun i => g D * u i, Pi, fun i => A.mul_mem (hgA D) (huA i), ?_, fun i hi => ?_, ?_, hPim, fun z hz => ?_⟩
  · rw [map_mul, hwD, hu0, one_mul]
  · have h := huδ i
    rw [if_neg (by omega), sub_zero] at h
    rw [map_mul, hwD, one_mul]; exact h.trans_lt hδ
  · rw [tendsto_order]
    refine ⟨fun a ha => absurd ha (not_lt.2 zero_le), fun a ha => Filter.eventually_atTop.2 ?_⟩
    obtain ⟨N, hN⟩ := hus a ha
    exact ⟨N, fun n hn => by rw [map_mul, hwD, one_mul]; exact hN n hn⟩
  · have hsmall : ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n, N ≤ n → w (u n * z ^ n) < ε := fun ε hε =>
      (hus ε hε).imp fun N h n hn => by
        rw [map_mul, map_pow]; exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hz)).trans_lt (h n hn)
    obtain ⟨s0, hs0⟩ := exists_valuationHasSum_of_tendsto_zero w hc hsmall
    refine ⟨g D * s0, valuationHasSum_congr w (fun i => by ring) (valuationHasSum_mul_left w (g D) hs0), ?_⟩
    have h1 := valuationHasSum_mul_left w (g D) (valuationHasSum_mulPolynomialCoeff_mul_pow w hs0 (Pi.map A.subtype))
    refine valuationHasSum_congr w (fun m => ?_) (by rw [← mul_assoc] at h1; exact h1)
    rw [← hfu m]; simp only [f]; rw [← mul_assoc, mul_inv_cancel_left₀ hgD0]

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

theorem weierstrass_frobenius_division (p : ℕ) [Fact p.Prime] : WeierstrassFrobeniusDivision.{u} p := weierstrassFrobeniusDivision_of_tateWeierstrassPreparation tate_weierstrass_preparation

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
