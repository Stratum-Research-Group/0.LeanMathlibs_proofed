import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.RestrictedSeries
open scoped NNReal
open Polynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PrimitiveElementLift

open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition MvPowerSeries

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {σ : Type} [Fintype σ] [LinearOrder σ]

def goodReductionSet (B : Subfield Q) : Subring (MvPowerSeries σ Q) where
  carrier := {S | IsBounded S ∧ ∀ I, coeff I S ∈ B}
  mul_mem' {S T} hS hT := by
    classical
    refine ⟨hasBoundedCoeffs_mul hS.1 hT.1, fun I => ?_⟩
    rw [MvPowerSeries.coeff_mul]; exact B.sum_mem fun x _ => B.mul_mem (hS.2 _) (hT.2 _)
  one_mem' := ⟨hasBoundedCoeffs_one, fun I => by
    classical
    rw [MvPowerSeries.coeff_one]; split_ifs; exacts [B.one_mem, B.zero_mem]⟩
  add_mem' {S T} hS hT := ⟨hasBoundedCoeffs_add hS.1 hT.1, fun I => by rw [map_add]; exact B.add_mem (hS.2 I) (hT.2 I)⟩
  zero_mem' := ⟨hasBoundedCoeffs_zero, fun I => by simp⟩
  neg_mem' {S} hS := ⟨hasBoundedCoeffs_neg hS.1, fun I => by rw [map_neg]; exact B.neg_mem (hS.2 I)⟩

lemma C_mem_integralSubring (B : Subfield Q) {c : Q} (hc : c ∈ B) : (C c : MvPowerSeries σ Q) ∈ goodReductionSet B := by
  classical
  refine ⟨hasBoundedCoeffs_C c, fun I => ?_⟩
  rw [MvPowerSeries.coeff_C]; split_ifs; exacts [hc, B.zero_mem]

def zeroLocus (B : Subfield Q) (ζ : MvPowerSeries σ Q → Q)
    (hadd : ∀ S ∈ goodReductionSet B, ∀ T ∈ goodReductionSet B, ζ (S + T) = ζ S + ζ T)
    (hmul : ∀ S ∈ goodReductionSet B, ∀ T ∈ goodReductionSet B, ζ (S * T) = ζ S * ζ T)
    (hC : ∀ c ∈ B, ζ (C c) = c) : goodReductionSet (σ := σ) B →+* Q where
  toFun S := ζ S
  map_one' := by
    have := hC 1 B.one_mem; rw [map_one] at this; exact this
  map_mul' S T := hmul S S.2 T T.2
  map_zero' := by
    have := hC 0 B.zero_mem; rw [map_zero] at this; exact this
  map_add' S T := hadd S S.2 T T.2

variable [CompleteSpace Q]

noncomputable def extensionRing (B : Subfield Q) (t : σ → Q) (ht : ∀ s, ‖t s‖ < 1) : goodReductionSet (σ := σ) B →+* Q where
  toFun S := evalAt t S
  map_one' := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.eval_one t
  map_mul' S T := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.eval_mul ht S.2.1 T.2.1
  map_zero' := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.eval_zero t
  map_add' S T := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.eval_add ht S.2.1 T.2.1

lemma norm_eval_le_radius {t : σ → Q} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ht : ∀ s, ‖t s‖ ≤ r)
    {S : MvPowerSeries σ Q} (h0 : constantCoeff S = 0) (h1 : ∀ I, ‖coeff I S‖ ≤ 1) :
    ‖evalAt t S‖ ≤ r := by
  refine norm_tsum_le_of_le hr0 fun I => ?_
  by_cases hI : I = 0
  · subst hI; rw [coeff_zero_eq_constantCoeff_apply, h0, zero_mul, norm_zero]; exact hr0
  · rw [norm_mul]
    have hd : 1 ≤ I.degree := by
      rcases Nat.eq_zero_or_pos I.degree with h | h
      · exact absurd ((Finsupp.degree_eq_zero_iff I).1 h) hI
      · exact h
    calc ‖coeff I S‖ * ‖Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial t I‖ ≤ 1 * r ^ I.degree :=
          mul_le_mul (h1 I) (norm_monomial_le hr0 ht I) (norm_nonneg _) zero_le_one
      _ ≤ r := by rw [one_mul]; exact (pow_le_pow_of_le_one hr0 hr1 hd).trans (by rw [pow_one])

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma norm_le_one_of_eval_eq_zero (c : ℕ → Q) (e : ℕ) (hc : ∀ i, ‖c i‖ ≤ 1) (he : ‖c e‖ = 1) (y : Q)
    (h : ‖∑ i ∈ Finset.range (e + 1), c i * y ^ i‖ < 1) : ‖y‖ ≤ 1 := by
  by_contra hy
  push Not at hy
  have hlt : ‖∑ i ∈ Finset.range e, c i * y ^ i‖ < ‖c e * y ^ e‖ := by
    rw [norm_mul, he, one_mul, norm_pow]
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · subst h0; simp
    have hne : (Finset.range e).Nonempty := ⟨0, Finset.mem_range.2 h0⟩
    obtain ⟨i, hi, hmax⟩ := (Finset.range e).exists_max_image (fun i => ‖c i * y ^ i‖) hne
    refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
      fun j hj => hmax j hj) ?_
    rw [norm_mul, norm_pow]
    calc ‖c i‖ * ‖y‖ ^ i ≤ 1 * ‖y‖ ^ i := mul_le_mul_of_nonneg_right (hc i) (by positivity)
      _ < ‖y‖ ^ e := by rw [one_mul]; exact pow_lt_pow_right₀ hy (Finset.mem_range.1 hi)
  rw [Finset.sum_range_succ, add_comm, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne',
    max_eq_left hlt.le, norm_mul, he, one_mul, norm_pow] at h
  exact absurd h (not_lt.2 (one_le_pow₀ hy.le))

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PrimitiveElementLift
