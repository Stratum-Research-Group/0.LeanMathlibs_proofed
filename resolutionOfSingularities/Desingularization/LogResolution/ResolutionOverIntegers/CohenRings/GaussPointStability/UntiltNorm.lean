import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LaurentMonomialGeneration
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GenericPointRestricted
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrinciple
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallRadiusBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistFunctoriality
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistUltrametric
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SaturatedMonomialAlgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart
open NNReal
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O}

theorem untiltNorm_le_of_mem_span_singleton {ξ ζ : WittVector p O} (h : ζ ∈ Ideal.span {ξ}) (x : WittVector p O) :
    untiltNorm V ξ x ≤ untiltNorm V ζ x := by
  unfold untiltNorm
  have h1 : Ideal.span ({WittVector.teichmuller p 1, ζ} : Set (WittVector p O)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_insert _ _))
      (by rw [map_one]; exact isUnit_one)
  refine le_csInf ?_ ?_
  · exact ⟨V.v 1, 1, by rw [Set.mem_ofPred_eq, h1]; trivial, rfl⟩
  rintro _ ⟨c, hc, rfl⟩
  apply csInf_le (OrderBot.bddBelow _)
  refine ⟨c, ?_, rfl⟩
  have hle : Ideal.span ({WittVector.teichmuller p c, ζ} : Set (WittVector p O)) ≤
      Ideal.span {WittVector.teichmuller p c, ξ} := by
    rw [Ideal.span_le]
    intro y hy
    rcases hy with rfl | hy
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      have hs : Ideal.span ({ξ} : Set (WittVector p O)) ≤
          Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) :=
        (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
      exact hs h
  exact hle hc

variable (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
include hN hξ

theorem untiltNorm_zero : untiltNorm V ξ 0 = 0 := ((hN ξ hξ).2.2.2.2.1 0).2 (Ideal.zero_mem _)

theorem untiltNorm_one : untiltNorm V ξ 1 = 1 := (hN ξ hξ).2.2.2.2.2.2.2.2.2.1 1 isUnit_one

theorem untiltNorm_mul (x y : WittVector p O) : untiltNorm V ξ (x * y) = untiltNorm V ξ x * untiltNorm V ξ y :=
  (hN ξ hξ).2.1 x y

theorem untiltNorm_pow (x : WittVector p O) (n : ℕ) : untiltNorm V ξ (x ^ n) = untiltNorm V ξ x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, untiltNorm_one hN hξ]
  | succ n ih => rw [pow_succ, pow_succ, untiltNorm_mul hN hξ, ih]

theorem untiltNorm_prod {ι : Type*} (s : Finset ι) (f : ι → WittVector p O) :
    untiltNorm V ξ (∏ i ∈ s, f i) = ∏ i ∈ s, untiltNorm V ξ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, untiltNorm_one hN hξ]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, untiltNorm_mul hN hξ, ih]

theorem untiltNorm_add_le_max (x y : WittVector p O) : untiltNorm V ξ (x + y) ≤ max (untiltNorm V ξ x) (untiltNorm V ξ y) :=
  (hN ξ hξ).2.2.1 x y

theorem untiltNorm_neg (x : WittVector p O) : untiltNorm V ξ (-x) = untiltNorm V ξ x := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.untiltNorm_neg V hN hξ x

theorem untiltNorm_le_one (x : WittVector p O) : untiltNorm V ξ x ≤ 1 := (hN ξ hξ).2.2.2.2.2.1 x

theorem untiltNorm_add_eq_of_lt (x y : WittVector p O) (h : untiltNorm V ξ y < untiltNorm V ξ x) :
    untiltNorm V ξ (x + y) = untiltNorm V ξ x := by
  refine le_antisymm ((untiltNorm_add_le_max hN hξ x y).trans (max_le le_rfl h.le)) ?_
  have e : x = (x + y) + (-y) := by ring
  have h2 := untiltNorm_add_le_max hN hξ (x + y) (-y)
  rw [← e, untiltNorm_neg hN hξ] at h2
  rcases le_max_iff.1 h2 with h3 | h3
  · exact h3
  · exact absurd (lt_of_le_of_lt h3 h) (lt_irrefl _)

theorem untiltNorm_sum_lt {ι : Type*} (s : Finset ι) (f : ι → WittVector p O) (r : ℝ≥0) (hr : 0 < r)
    (h : ∀ i ∈ s, untiltNorm V ξ (f i) < r) : untiltNorm V ξ (∑ i ∈ s, f i) < r := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, untiltNorm_zero hN hξ]; exact hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (untiltNorm_add_le_max hN hξ _ _) (max_lt (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem untiltNorm_mul_sub_mul_lt {a a' b b' : WittVector p O} {r r' : ℝ≥0} (hr : 0 < r) (hr' : 0 < r')
    (ha' : untiltNorm V ξ a' = r) (hb : untiltNorm V ξ b = r')
    (hda : untiltNorm V ξ (a - a') < r) (hdb : untiltNorm V ξ (b - b') < r') :
    untiltNorm V ξ (a * b - a' * b') < r * r' := by
  have e : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
  rw [e]
  refine lt_of_le_of_lt (untiltNorm_add_le_max hN hξ _ _) (max_lt ?_ ?_)
  · rw [untiltNorm_mul hN hξ, hb]; exact mul_lt_mul_of_pos_right hda hr'
  · rw [untiltNorm_mul hN hξ, ha']; exact mul_lt_mul_of_pos_left hdb hr

theorem untiltNorm_pow_sub_pow_lt {a a' : WittVector p O} {r : ℝ≥0} (hr : 0 < r) (ha : untiltNorm V ξ a = r)
    (ha' : untiltNorm V ξ a' = r)
    (hd : untiltNorm V ξ (a - a') < r) (n : ℕ) : untiltNorm V ξ (a ^ n - a' ^ n) < r ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, sub_self, untiltNorm_zero hN hξ, pow_zero]; exact one_pos
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ]
    exact untiltNorm_mul_sub_mul_lt hN hξ (pow_pos hr n) hr (by rw [untiltNorm_pow hN hξ, ha']) ha ih hd

theorem untiltNorm_prod_pow_sub_prod_pow_lt {ι : Type*} (s : Finset ι) (x y : ι → WittVector p O) (a : ι → ℕ)
    (r : ι → ℝ≥0)
    (hr : ∀ i ∈ s, 0 < r i) (hx : ∀ i ∈ s, untiltNorm V ξ (x i) = r i)
    (hy : ∀ i ∈ s, untiltNorm V ξ (y i) = r i)
    (hd : ∀ i ∈ s, untiltNorm V ξ (x i - y i) < r i) :
    untiltNorm V ξ (∏ i ∈ s, x i ^ a i - ∏ i ∈ s, y i ^ a i) < ∏ i ∈ s, r i ^ a i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, sub_self, untiltNorm_zero hN hξ]; exact one_pos
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.prod_insert hb, Finset.prod_insert hb]
    have hm := Finset.mem_insert_self b s
    have hs : ∀ i ∈ s, i ∈ insert b s := fun i hi => Finset.mem_insert_of_mem hi
    refine untiltNorm_mul_sub_mul_lt hN hξ (pow_pos (hr b hm) _)
      (Finset.prod_pos fun i hi => pow_pos (hr i (hs i hi)) _)
      (by rw [untiltNorm_pow hN hξ, hy b hm]) ?_
      (untiltNorm_pow_sub_pow_lt hN hξ (hr b hm) (hx b hm) (hy b hm) (hd b hm) _)
      (ih (fun i hi => hr i (hs i hi)) (fun i hi => hx i (hs i hi)) (fun i hi => hy i (hs i hi))
        (fun i hi => hd i (hs i hi)))
    rw [untiltNorm_prod hN hξ]
    exact Finset.prod_congr rfl fun i hi => by rw [untiltNorm_pow hN hξ, hx i (hs i hi)]
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SaturatedMonomialAlgebra
