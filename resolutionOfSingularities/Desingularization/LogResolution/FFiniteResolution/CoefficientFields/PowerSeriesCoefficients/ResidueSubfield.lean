import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.TaylorShiftStrassmannIndex
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.RootOfUnityAverage
import Mathlib.FieldTheory.SeparableDegree
open scoped NNReal
open Polynomial Finset
universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FoldReexpansionIndex
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ValuationSummation Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ValuationSums

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

theorem residue_eq_zero_iff_valuation_lt_one (x : w.valuationSubring) : IsLocalRing.residue w.valuationSubring x = 0 ↔ w (x : Ω) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]

def residueSubfield (L : Subfield Ω) : Subfield (IsLocalRing.ResidueField w.valuationSubring) where
  carrier := {r | ∃ x : w.valuationSubring, (x : Ω) ∈ L ∧ IsLocalRing.residue _ x = r}
  mul_mem' := by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x * y, L.mul_mem hx hy, map_mul _ _ _⟩
  one_mem' := ⟨1, L.one_mem, map_one _⟩
  add_mem' := by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x + y, L.add_mem hx hy, map_add _ _ _⟩
  zero_mem' := ⟨0, L.zero_mem, map_zero _⟩
  neg_mem' := by rintro _ ⟨x, hx, rfl⟩; exact ⟨-x, L.neg_mem hx, map_neg _ _⟩
  inv_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases h : w (x : Ω) < 1
    · rw [(residue_eq_zero_iff_valuation_lt_one w x).2 h, inv_zero]; exact ⟨0, L.zero_mem, map_zero _⟩
    · have h1 : w (x : Ω) = 1 := le_antisymm x.2 (not_lt.1 h)
      have h0 : (x : Ω) ≠ 0 := fun h0 => by rw [h0, map_zero] at h1; exact zero_ne_one h1
      refine ⟨⟨(x : Ω)⁻¹, by show w _ ≤ 1; rw [map_inv₀, h1, inv_one]⟩, L.inv_mem hx, ?_⟩
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← map_mul, ← map_one (IsLocalRing.residue _)]
      congr 1
      exact Subtype.ext (inv_mul_cancel₀ h0)

theorem one_le_valuation_sum_mul_pow_of_coeff_eq_one (L : Subfield Ω) {ζ a : Ω} (hζ : w ζ ≤ 1) (j : ℕ) (ha : a ∈ L) (hza : w (ζ ^ p ^ j - a) < 1)
    (hmin : ∀ i < j, ∀ b ∈ L, 1 ≤ w (ζ ^ p ^ i - b)) (c : ℕ → Ω) (hc : ∀ i, c i ∈ L ∧ w (c i) ≤ 1) (i0 : ℕ)
    (hi0 : i0 < p ^ j) (h1 : w (c i0) = 1) : 1 ≤ w (∑ i ∈ range (p ^ j), c i * ζ ^ i) := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  have hp : p.Prime := Fact.out
  let ρ := IsLocalRing.residue w.valuationSubring
  haveI : CharP (IsLocalRing.ResidueField w.valuationSubring) p := (CharP.charP_iff_prime_eq_zero hp).2 (by
    rw [← map_natCast ρ, residue_eq_zero_iff_valuation_lt_one]; simp)
  haveI : CharP (residueSubfield w L) p := (residueSubfield w L).subtype.charP (residueSubfield w L).subtype.injective p
  haveI : ExpChar (residueSubfield w L) p := ExpChar.prime hp
  let z : w.valuationSubring := ⟨ζ, hζ⟩
  have hzp : ∀ n : ℕ, w (ζ ^ n) ≤ 1 := fun n => by rw [map_pow]; exact pow_le_one₀ zero_le hζ
  have ha1 : w a ≤ 1 := by
    rw [show a = ζ ^ p ^ j - (ζ ^ p ^ j - a) by ring]
    exact (w.map_sub _ _).trans (max_le (hzp _) hza.le)
  have hpow : (ρ z) ^ p ^ j ∈ (algebraMap (residueSubfield w L) (IsLocalRing.ResidueField w.valuationSubring)).range := by
    refine ⟨⟨ρ ⟨a, ha1⟩, ⟨a, ha1⟩, ha, rfl⟩, ?_⟩
    show ρ ⟨a, ha1⟩ = _
    rw [← map_pow, eq_comm, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff_valuation_lt_one]
    exact hza
  obtain ⟨m, y, hm⟩ := (minpoly.natSepDegree_eq_one_iff_eq_X_pow_sub_C p).1
    ((minpoly.natSepDegree_eq_one_iff_pow_mem p).2 ⟨j, hpow⟩)
  have hjm : j ≤ m := by
    by_contra h
    obtain ⟨b, hb, hby⟩ := y.2
    have h2 := minpoly.aeval (residueSubfield w L) (ρ z)
    rw [hm, map_sub, map_pow, aeval_X, aeval_C] at h2
    have h3 : ρ (z ^ p ^ m - b) = 0 := by rw [map_sub, map_pow, hby]; exact h2
    exact absurd ((residue_eq_zero_iff_valuation_lt_one w _).1 h3) (not_lt.2 (hmin m (not_le.1 h) b hb))
  let cb : ℕ → residueSubfield w L := fun i => ⟨ρ ⟨c i, (hc i).2⟩, ⟨c i, (hc i).2⟩, (hc i).1, rfl⟩
  let P : Polynomial (residueSubfield w L) := ∑ i ∈ range (p ^ j), monomial i (cb i)
  have hco : P.coeff i0 = cb i0 := by
    simp only [P, finsetSum_coeff, Polynomial.coeff_monomial_apply]
    rw [Finset.sum_ite_eq' (range (p ^ j)) i0, if_pos (Finset.mem_range.2 hi0)]
  have hP0 : P ≠ 0 := fun h => by
    rw [h, coeff_zero] at hco
    have := (residue_eq_zero_iff_valuation_lt_one w ⟨c i0, (hc i0).2⟩).1 (congrArg Subtype.val hco.symm)
    exact absurd this (by simp [h1])
  have hev : aeval (ρ z) P = 0 := by
    have e : aeval (ρ z) P = ρ (∑ i ∈ range (p ^ j), (⟨c i, (hc i).2⟩ : w.valuationSubring) * z ^ i) := by
      simp only [P, map_sum, aeval_monomial, map_mul, map_pow]; rfl
    rw [e, residue_eq_zero_iff_valuation_lt_one]
    push_cast
    exact hlt
  have hd := minpoly.degree_le_of_ne_zero (residueSubfield w L) (ρ z) hP0 hev
  rw [hm, degree_X_pow_sub_C (pow_pos hp.pos m)] at hd
  have hd2 : P.degree < (p ^ j : ℕ) := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i hi => ?_)
    exact (degree_monomial_le _ _).trans_lt (by exact_mod_cast Finset.mem_range.1 hi)
  have := hd.trans_lt hd2
  have h5 : p ^ m < p ^ j := by exact_mod_cast this
  exact absurd h5 (not_lt.2 (Nat.pow_le_pow_right hp.pos hjm))

theorem valuation_coeff_le_valuation_eval_of_near (L : Subfield Ω) {ζ a : Ω} (hζ : w ζ ≤ 1) (j : ℕ) (ha : a ∈ L) (hza : w (ζ ^ p ^ j - a) < 1)
    (hmin : ∀ i < j, ∀ b ∈ L, 1 ≤ w (ζ ^ p ^ i - b)) (P : Polynomial Ω) (hd : P.natDegree < p ^ j)
    (hP : ∀ i, ∀ ε : ℝ≥0, 0 < ε → ∃ b ∈ L, w (P.coeff i - b) < ε) {z : Ω} (hz : w (z - ζ) < 1) (i : ℕ) :
    w (P.coeff i) ≤ w (P.eval z) := by
  classical
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image (range (p ^ j)) (fun i => w (P.coeff i))
    ⟨0, Finset.mem_range.2 (by omega)⟩
  have hall : ∀ i, w (P.coeff i) ≤ w (P.coeff i0) := fun i => by
    by_cases h : i < p ^ j
    · exact hmax i (Finset.mem_range.2 h)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]; exact zero_le
  refine (hall i).trans ?_
  rcases eq_or_lt_of_le (zero_le (a := w (P.coeff i0))) with h0 | h0
  · rw [← h0]; exact zero_le
  choose b hb hbb using fun i => hP i _ h0
  have hb0 : w (b i0) = w (P.coeff i0) := w.map_eq_of_sub_lt (by rw [Valuation.map_sub_swap]; exact hbb i0)
  have hbn : b i0 ≠ 0 := fun h => by rw [h, map_zero] at hb0; exact h0.ne hb0
  have hble : ∀ i, w (b i) ≤ w (P.coeff i0) := fun i => by
    rw [show b i = P.coeff i - (P.coeff i - b i) by ring]
    exact (w.map_sub _ _).trans (max_le (hall i) (hbb i).le)
  have h1 := one_le_valuation_sum_mul_pow_of_coeff_eq_one w L hζ j ha hza hmin (fun i => b i / b i0)
    (fun i => ⟨L.div_mem (hb i) (hb i0), by rw [map_div₀, hb0]; exact div_le_one_of_le₀ (hble i) zero_le⟩) i0
    (Finset.mem_range.1 hi0) (by simp [div_self hbn])
  have h2 : w (P.coeff i0) ≤ w (∑ i ∈ range (p ^ j), b i * ζ ^ i) := by
    have e : ∑ i ∈ range (p ^ j), b i * ζ ^ i = b i0 * ∑ i ∈ range (p ^ j), b i / b i0 * ζ ^ i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by field_simp
    rw [e, map_mul, hb0]
    exact le_mul_of_one_le_right zero_le h1
  have hz1 : w z ≤ 1 := by
    rw [show z = (z - ζ) + ζ by ring]; exact (w.map_add _ _).trans (max_le hz.le hζ)
  have h3 : w (P.eval z - ∑ i ∈ range (p ^ j), b i * ζ ^ i) < w (P.coeff i0) := by
    rw [eval_eq_sum_range' hd, ← Finset.sum_sub_distrib]
    refine w.map_sum_lt h0.ne' fun i _ => ?_
    rw [show P.coeff i * z ^ i - b i * ζ ^ i = (P.coeff i - b i) * z ^ i + b i * (z ^ i - ζ ^ i) by ring]
    refine (w.map_add _ _).trans_lt (max_lt ?_ ?_)
    · rw [map_mul, map_pow]
      exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hz1)).trans_lt (hbb i)
    · rw [map_mul]
      exact (mul_le_mul' (hble i) (valuation_pow_sub_pow_le w hz1 hζ i)).trans_lt (mul_lt_of_lt_one_right h0 hz)
  rw [w.map_eq_of_sub_lt (h3.trans_le h2)]
  exact h2

theorem valuation_coeff_lt_of_forall_valuation_eq_one [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p] (c : ℕ → Ω) {B : ℝ≥0} (hB : 0 < B) (N0 : ℕ)
    (hN0 : ∀ n, N0 ≤ n → w (c n) < B) (h : ∀ ω : Ω, w ω = 1 → ∃ F, ValuationHasSum w (fun i => c i * ω ^ i) F ∧ w F < B) (i : ℕ) :
    w (c i) < B := by
  have hp : p.Prime := Fact.out
  set N := p * (N0 + i + 1) + 1 with hNdef
  have hN1 : (N : Ω) = 1 := by rw [hNdef]; push_cast; rw [CharP.cast_eq_zero Ω p]; ring
  haveI : NeZero (N : Ω) := ⟨by rw [hN1]; exact one_ne_zero⟩
  have hdN : N0 + i < N := by have := hp.one_lt; nlinarith
  obtain ⟨ζ, hζr⟩ := IsAlgClosed.exists_root (cyclotomic N Ω) (degree_cyclotomic_pos N Ω (by omega)).ne'
  have hζ : IsPrimitiveRoot ζ N := isRoot_cyclotomic_iff.1 hζr
  have hwζ : w ζ = 1 := by
    have := congrArg w hζ.pow_eq_one
    rw [map_pow, map_one] at this
    exact (pow_eq_one_iff_of_nonneg zero_le (by omega)).1 this
  have hS : ∀ ω : Ω, w ω = 1 → w (∑ m ∈ range N, c m * ω ^ m) < B := fun ω hω => by
    obtain ⟨F, hF, hFB⟩ := h ω hω
    obtain ⟨M, hM⟩ := hF B hB
    have e : ∑ m ∈ range N, c m * ω ^ m = F - (F - ∑ m ∈ range (max M N), c m * ω ^ m) -
        ∑ m ∈ Ico N (max M N), c m * ω ^ m := by
      rw [Finset.sum_Ico_eq_sub _ (le_max_right M N)]; ring
    rw [e]
    refine (w.map_sub _ _).trans_lt (max_lt ((w.map_sub _ _).trans_lt (max_lt hFB (hM _ (le_max_left _ _)))) ?_)
    refine w.map_sum_lt hB.ne' fun m hm => ?_
    rw [map_mul, map_pow, hω, one_pow, mul_one]
    exact hN0 m (by have := (Finset.mem_Ico.1 hm).1; omega)
  have e : c i = ∑ t ∈ range N, (ζ ^ t) ^ (N - i) * ∑ m ∈ range N, c m * (ζ ^ t) ^ m := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ m ∈ range N, ∑ t ∈ range N, (ζ ^ t) ^ (N - i) * (c m * (ζ ^ t) ^ m) = if m = i then c i else 0 := by
      intro m hm
      have hm' := Finset.mem_range.1 hm
      rw [Finset.sum_congr rfl (g := fun t => c m * (ζ ^ t) ^ (N - i + m)) (fun t _ => by rw [pow_add]; ring),
        ← Finset.mul_sum, RootOfUnityAverage.sum_range_pow_pow_eq_ite hζ]
      by_cases hmi : m = i
      · subst hmi
        rw [if_pos (by rw [Nat.sub_add_cancel (by omega)]), if_pos rfl, hN1, mul_one]
      · rw [if_neg, if_neg hmi, mul_zero]
        rintro ⟨d, hd⟩
        rcases d with _ | _ | d
        · omega
        · omega
        · have : N * (d + 1 + 1) = N * d + N + N := by ring
          omega
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' (range N) i, if_pos (Finset.mem_range.2 (by omega))]
  rw [e]
  refine w.map_sum_lt hB.ne' fun t _ => ?_
  have h1 : w (ζ ^ t) = 1 := by rw [map_pow, hwζ, one_pow]
  rw [map_mul, map_pow, h1, one_pow, one_mul]
  exact hS _ h1

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FoldReexpansionIndex
