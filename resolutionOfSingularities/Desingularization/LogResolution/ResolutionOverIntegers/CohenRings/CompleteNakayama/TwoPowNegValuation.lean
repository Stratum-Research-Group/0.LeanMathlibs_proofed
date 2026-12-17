import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.TiltingSncComparison
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.IntegralOverIdealDvrCriterion
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison

open IsLocalRing NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u

namespace TwoPowNegAbsoluteValue

noncomputable def twoPowNeg (n : ℕ∞) : ℝ≥0 := if n = ⊤ then 0 else (2⁻¹ : ℝ≥0) ^ n.toNat

theorem twoPowNeg_top : twoPowNeg ⊤ = 0 := by simp [twoPowNeg]

theorem twoPowNeg_coe (n : ℕ) : twoPowNeg n = (2⁻¹ : ℝ≥0) ^ n := by simp [twoPowNeg]

theorem twoPowNeg_add (a b : ℕ∞) : twoPowNeg (a + b) = twoPowNeg a * twoPowNeg b := by
  induction a using ENat.recTopCoe with
  | top => simp [twoPowNeg_top]
  | coe a =>
    induction b using ENat.recTopCoe with
    | top => simp [twoPowNeg_top]
    | coe b => rw [← ENat.coe_add, twoPowNeg_coe, twoPowNeg_coe, twoPowNeg_coe, pow_add]

theorem twoPowNeg_le_one (a : ℕ∞) : twoPowNeg a ≤ 1 := by
  induction a using ENat.recTopCoe with
  | top => simp [twoPowNeg_top]
  | coe a => rw [twoPowNeg_coe]; exact pow_le_one₀ zero_le (by norm_num)

theorem twoPowNeg_le_of_le {a b : ℕ∞} (h : a ≤ b) : twoPowNeg b ≤ twoPowNeg a := by
  induction b using ENat.recTopCoe with
  | top => simp [twoPowNeg_top]
  | coe b =>
    induction a using ENat.recTopCoe with
    | top => exact absurd h (by simp)
    | coe a =>
      rw [twoPowNeg_coe, twoPowNeg_coe]
      exact pow_le_pow_of_le_one zero_le (by norm_num) (by exact_mod_cast h)

theorem twoPowNeg_lt_one_iff (a : ℕ∞) : twoPowNeg a < 1 ↔ a ≠ 0 := by
  induction a using ENat.recTopCoe with
  | top => simp [twoPowNeg_top]
  | coe a =>
    rw [twoPowNeg_coe, Ne, Nat.cast_eq_zero]
    constructor
    · rintro h rfl
      simp at h
    · intro h
      exact pow_lt_one₀ zero_le (by norm_num) h

theorem twoPowNeg_eq_zero_iff (a : ℕ∞) : twoPowNeg a = 0 ↔ a = ⊤ := by
  induction a using ENat.recTopCoe with
  | top => simp [twoPowNeg_top]
  | coe a => rw [twoPowNeg_coe]; simp

theorem twoPowNeg_min (a b : ℕ∞) : twoPowNeg (min a b) = max (twoPowNeg a) (twoPowNeg b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_left (twoPowNeg_le_of_le h)]
  · rw [min_eq_right h, max_eq_right (twoPowNeg_le_of_le h)]

section
variable {K : Type*} [Field K] (W : ValuationSubring K) [IsDiscreteValuationRing W]

noncomputable def twoPowNegAddVal (x : W) : ℝ≥0 := twoPowNeg (IsDiscreteValuationRing.addVal W x)

theorem twoPowNegAddVal_mul (x y : W) : twoPowNegAddVal W (x * y) = twoPowNegAddVal W x * twoPowNegAddVal W y := by
  simp only [twoPowNegAddVal, IsDiscreteValuationRing.addVal_mul, twoPowNeg_add]

theorem twoPowNegAddVal_add_le_max (x y : W) : twoPowNegAddVal W (x + y) ≤ max (twoPowNegAddVal W x) (twoPowNegAddVal W y) := by
  simp only [twoPowNegAddVal]
  rw [← twoPowNeg_min]
  exact twoPowNeg_le_of_le IsDiscreteValuationRing.addVal_add

theorem twoPowNegAddVal_zero : twoPowNegAddVal W 0 = 0 := by simp [twoPowNegAddVal, twoPowNeg_top]

theorem twoPowNegAddVal_one : twoPowNegAddVal W 1 = 1 := by
  simp only [twoPowNegAddVal, IsDiscreteValuationRing.addVal_one]
  exact_mod_cast twoPowNeg_coe 0

theorem twoPowNegAddVal_le_one (x : W) : twoPowNegAddVal W x ≤ 1 := twoPowNeg_le_one _

theorem twoPowNegAddVal_lt_one_iff (x : W) : twoPowNegAddVal W x < 1 ↔ x ∈ maximalIdeal W := by
  rw [twoPowNegAddVal, twoPowNeg_lt_one_iff, Ne, IsDiscreteValuationRing.addVal_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff]

theorem twoPowNegAddVal_eq_zero_iff (x : W) : twoPowNegAddVal W x = 0 ↔ x = 0 := by
  rw [twoPowNegAddVal, twoPowNeg_eq_zero_iff, IsDiscreteValuationRing.addVal_eq_top_iff]

end

theorem exists_eq_mul_of_isIntegralOverIdeal_span_singleton {B : Type*} [CommRing B] [IsDomain B] [IsIntegrallyClosed B] (s a : B) (hs : s ≠ 0)
    (h : IsIntegralOverIdeal (Ideal.span {s}) a) : ∃ b, a = s * b := by
  obtain ⟨n, c, hc, he⟩ := h
  have hd : ∀ j < n, ∃ d, c j = d * s ^ (n - j) := fun j hj => by
    have h1 := hc j hj
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at h1
    obtain ⟨d, hd⟩ := h1
    exact ⟨d, hd.symm⟩
  choose! d hd using hd
  have hs' : algebraMap B (FractionRing B) s ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective B (FractionRing B))).mpr hs
  obtain ⟨q, hqdef⟩ : ∃ q, q = algebraMap B (FractionRing B) a / algebraMap B (FractionRing B) s := ⟨_, rfl⟩
  have ha : algebraMap B (FractionRing B) a = q * algebraMap B (FractionRing B) s := by
    rw [hqdef, div_mul_cancel₀ _ hs']
  have hq : q ^ n = ∑ j ∈ Finset.range n, algebraMap B (FractionRing B) (d j) * q ^ j := by
    have h1 := congrArg (algebraMap B (FractionRing B)) he
    simp only [map_pow, map_sum, map_mul, ha] at h1
    have h2 : ∑ j ∈ Finset.range n, algebraMap B (FractionRing B) (c j) * (q * algebraMap B (FractionRing B) s) ^ j
        = (∑ j ∈ Finset.range n, algebraMap B (FractionRing B) (d j) * q ^ j) * algebraMap B (FractionRing B) s ^ n := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [hd j hj', map_mul, map_pow, mul_pow]
      conv_rhs => rw [← Nat.sub_add_cancel hj'.le]
      rw [pow_add]
      ring
    rw [h2, mul_pow] at h1
    exact mul_right_cancel₀ (pow_ne_zero n hs') h1
  have hdeg : (∑ j ∈ Finset.range n, Polynomial.C (d j) * Polynomial.X ^ j).degree < (n : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun j hj => ?_
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le j (d j)) (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hj))
  have hint : IsIntegral B q := by
    refine ⟨Polynomial.X ^ n - ∑ j ∈ Finset.range n, Polynomial.C (d j) * Polynomial.X ^ j,
      Polynomial.monic_X_pow_sub hdeg, ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
      Polynomial.eval₂_C]
    rw [hq, sub_self]
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨b, IsFractionRing.injective B (FractionRing B) ?_⟩
  rw [ha, ← hb, map_mul, mul_comm]

end TwoPowNegAbsoluteValue

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.TwoPowNegAbsoluteValue

theorem memSpanOfNormLeAtPoints_of_completeSeminormIsUntiltNorm {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
    (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (κ : Type u) [Field κ] [CharP κ p]
    {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : FrobeniusLiftBase Λ p κ red s t φ)
    (hPT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.CompleteSeminormIsUntiltNorm V Λ κ red s t φ) : MemSpanOfNormLeAtPoints V Λ κ hB := by
  intro hAC hF1 B _ _ cc hpc hcomp _ _ z _ hcz hdom hic f g hg hall
  haveI := hdom
  haveI := hic
  by_contra hf
  by_cases hR : IsField (Localization.AtPrime z)
  · apply hf
    have hm := (IsLocalRing.isField_iff_maximalIdeal_eq.mp hR)
    have hu : IsUnit (algebraMap B (Localization.AtPrime z) g) := by
      rw [← IsLocalRing.notMem_maximalIdeal, hm, Ideal.mem_bot]
      exact hg
    rw [Ideal.span_singleton_eq_top.mpr hu]
    exact Submodule.mem_top
  have hni : ¬ IsIntegralOverIdeal (Ideal.span {algebraMap B (Localization.AtPrime z) g})
      (algebraMap B (Localization.AtPrime z) f) := by
    intro hi
    obtain ⟨b, hb⟩ := exists_eq_mul_of_isIntegralOverIdeal_span_singleton _ _ hg hi
    exact hf (Ideal.mem_span_singleton'.mpr ⟨b, by rw [hb, mul_comm]⟩)
  obtain ⟨W, hW, hRW, hmW, hlt⟩ : ∃ W : ValuationSubring (FractionRing (Localization.AtPrime z)),
      IsDiscreteValuationRing W ∧ (∀ r : Localization.AtPrime z, algebraMap _ (FractionRing _) r ∈ W) ∧
      (∀ a ∈ maximalIdeal (Localization.AtPrime z), W.valuation (algebraMap _ (FractionRing _) a) < 1) ∧
      W.valuation (algebraMap _ (FractionRing (Localization.AtPrime z)) (algebraMap B (Localization.AtPrime z) g)) <
        W.valuation (algebraMap _ (FractionRing (Localization.AtPrime z)) (algebraMap B (Localization.AtPrime z) f)) := by
    by_contra hne
    apply hni
    refine Desingularization.LogResolution.ExistenceOfResolution.closedPointDvrCriterionIntegralOverIdeal (Localization.AtPrime z) hR _ _ (fun W hW hRW hmW => ?_)
    refine ⟨algebraMap B (Localization.AtPrime z) g, Ideal.mem_span_singleton_self _, ?_⟩
    by_contra hle
    exact hne ⟨W, hW, hRW, hmW, lt_of_not_ge hle⟩
  let ι : B →+* FractionRing (Localization.AtPrime z) :=
    (algebraMap (Localization.AtPrime z) (FractionRing (Localization.AtPrime z))).comp
      (algebraMap B (Localization.AtPrime z))
  let ψ : B →+* W := ι.codRestrict W (fun b => hRW _)
  have hψ : ∀ b, ((ψ b : W) : FractionRing (Localization.AtPrime z)) = ι b := fun b => rfl
  let w : B → ℝ≥0 := fun b => twoPowNegAddVal W (ψ b)
  have hsemi : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsMulUltrametricSeminorm w := by
    refine ⟨?_, ?_, fun x y => ?_, fun x y => ?_⟩
    · simp only [w, map_zero, twoPowNegAddVal_zero]
    · simp only [w, map_one, twoPowNegAddVal_one]
    · simp only [w, map_mul, twoPowNegAddVal_mul]
    · simp only [w, map_add]; exact twoPowNegAddVal_add_le_max W _ _
  have hle1 : ∀ x, w x ≤ 1 := fun x => twoPowNegAddVal_le_one W _
  have hiff : ∀ b, b ∈ z ↔ w b < 1 := by
    intro b
    rw [show w b = twoPowNegAddVal W (ψ b) from rfl, twoPowNegAddVal_lt_one_iff, ValuationSubring.valuation_lt_one_iff, hψ,
      ← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime z) z b]
    constructor
    · exact hmW _
    · intro h
      by_contra hb
      have hu : IsUnit (algebraMap B (Localization.AtPrime z) b) := by
        rwa [← IsLocalRing.notMem_maximalIdeal]
      have hu' : IsUnit (ψ b) := by
        obtain ⟨u, hu⟩ := hu
        refine ⟨⟨ψ b, ⟨algebraMap _ _ (u⁻¹ : (Localization.AtPrime z)ˣ).val, hRW _⟩, ?_, ?_⟩, rfl⟩ <;>
          apply Subtype.ext <;> simp [hψ, ι, ← hu, ← map_mul]
      rw [ValuationSubring.valuation_eq_one_iff] at hu'
      exact absurd h (by rw [← hψ, hu']; exact lt_irrefl 1)
  obtain ⟨ξ, η, hdist, hnorm⟩ := hPT hB hAC hF1 B cc hpc hcomp w hsemi hle1 (fun x hx => (hiff x).mp (hcz hx))
  have key := hall ξ η hdist (fun b => by rw [hnorm]; exact hiff b)
  rw [hnorm, hnorm] at key
  have hf0 : ψ f ≠ 0 := by
    intro h0
    apply hf
    have : ι f = 0 := by rw [← hψ, h0]; rfl
    have : algebraMap B (Localization.AtPrime z) f = 0 :=
      IsFractionRing.injective (Localization.AtPrime z) (FractionRing (Localization.AtPrime z))
        (by rw [map_zero]; exact this)
    rw [this]; exact Ideal.zero_mem _
  have hf0' : ι f ≠ 0 := fun h => hf0 (Subtype.ext (by rw [hψ, h]; rfl))
  have hqW : ι g / ι f ∈ W := by
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
    exact (div_le_one₀ (by rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).mpr hf0')).mpr hlt.le
  let q : W := ⟨ι g / ι f, hqW⟩
  have hq1 : q ∈ maximalIdeal W := by
    rw [ValuationSubring.valuation_lt_one_iff]
    show W.valuation (ι g / ι f) < 1
    rw [map_div₀]
    exact (div_lt_one₀ (by rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).mpr hf0')).mpr hlt
  have hgq : ψ g = ψ f * q := Subtype.ext (by
    show ι g = ι f * (ι g / ι f)
    rw [mul_div_cancel₀ _ hf0'])
  have hwg : w g < w f := by
    show twoPowNegAddVal W (ψ g) < twoPowNegAddVal W (ψ f)
    rw [hgq, twoPowNegAddVal_mul]
    have h1 : twoPowNegAddVal W q < 1 := (twoPowNegAddVal_lt_one_iff W q).mpr hq1
    have h2 : 0 < twoPowNegAddVal W (ψ f) := by
      rw [pos_iff_ne_zero, Ne, twoPowNegAddVal_eq_zero_iff]; exact hf0
    calc twoPowNegAddVal W (ψ f) * twoPowNegAddVal W q < twoPowNegAddVal W (ψ f) * 1 := mul_lt_mul_of_pos_left h1 h2
      _ = twoPowNegAddVal W (ψ f) := mul_one _
  exact absurd key (not_le.mpr hwg)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
