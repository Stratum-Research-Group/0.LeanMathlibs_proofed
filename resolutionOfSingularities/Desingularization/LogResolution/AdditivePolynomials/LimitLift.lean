import Desingularization.LogResolution.AdditivePolynomials.ApproxLiftSequence
open scoped NNReal Topology
open Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.PBasisDigits
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames

variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}

noncomputable def limitLift (p : ℕ) (A : Subring P) {s : ℕ} (z : Fin s → P) (zs : Fin s → PowerSeries P)
    (φ₁ : P → PowerSeries P) (y : P) : PowerSeries P := coeffwiseLimit fun n => approxLift p A z zs φ₁ n y

section
variable [CharP P p] [Fact p.Prime] {P₀ N : Subfield P} {A : Subring P} {s : ℕ} {z : Fin s → P}
  {zs : Fin s → PowerSeries P} {φ₁ : P → PowerSeries P} {ε : ℝ} (H : IsApproxLift p P₀ N A z zs φ₁ ε)
include H

theorem IsApproxLift.limitLift_mem_restrictedSubring {y : P} (hy : InUnitBall A y) : limitLift p A z zs φ₁ y ∈ restrictedSubring N :=
  coeffwiseLimit_mem_restrictedSubring H.h0 H.h1 (one_lt_prime (p := p)) H.hN (fun n => H.coeffNormLe_approxLift_succ_sub n hy) fun n => (H.approxLift_mem_and_coeffNormLe_one n hy).1

theorem IsApproxLift.coeffNormLe_limitLift_sub_approxLift (n : ℕ) {y : P} (hy : InUnitBall A y) :
    CoeffNormLe (ε ^ (p ^ n)) (limitLift p A z zs φ₁ y - approxLift p A z zs φ₁ n y) :=
  coeffNormLe_coeffwiseLimit_sub H.h0 H.h1 (one_lt_prime (p := p)) (fun n => H.coeffNormLe_approxLift_succ_sub n hy) n

theorem IsApproxLift.coeffNormLe_limitLift_sub_initialLift {y : P} (hy : InUnitBall A y) : CoeffNormLe ε (limitLift p A z zs φ₁ y - φ₁ y) := by
  simpa [approxLift_zero] using H.coeffNormLe_limitLift_sub_approxLift 0 hy

theorem IsApproxLift.coeffNormLe_one_limitLift {y : P} (hy : InUnitBall A y) : CoeffNormLe 1 (limitLift p A z zs φ₁ y) := by
  have e : limitLift p A z zs φ₁ y = (limitLift p A z zs φ₁ y - φ₁ y) + φ₁ y := by ring
  rw [e]
  exact ((H.coeffNormLe_limitLift_sub_initialLift hy).mono H.h1.le).add (H.isApproxHom.bd y hy)

theorem IsApproxLift.limitLift_eq_sum_digitMonomial_mul_pow {y : P} (hy : InUnitBall A y) :
    limitLift p A z zs φ₁ y = ∑ I, digitMonomial zs I * limitLift p A z zs φ₁ (pBasisCoeff p A z y I) ^ p := by
  refine sub_eq_zero.1 (eq_zero_of_coeffNormLe_pow_pow H.h0 H.h1 (one_lt_prime (p := p)) fun n => ?_)
  have e : limitLift p A z zs φ₁ y - ∑ I, digitMonomial zs I * limitLift p A z zs φ₁ (pBasisCoeff p A z y I) ^ p =
      (limitLift p A z zs φ₁ y - approxLift p A z zs φ₁ (n + 1) y) +
      ∑ I, digitMonomial zs I * (approxLift p A z zs φ₁ n (pBasisCoeff p A z y I) - limitLift p A z zs φ₁ (pBasisCoeff p A z y I)) ^ p := by
    rw [approxLift_succ]; simp_rw [sub_pow_char, mul_sub]; rw [Finset.sum_sub_distrib]; ring
  rw [e]
  refine ((H.coeffNormLe_limitLift_sub_approxLift (n + 1) hy).mono (pow_pow_le_pow_pow_of_le H.h0 H.h1 (one_lt_prime (p := p)) (Nat.le_succ n))).add
    (coeffNormLe_sum _ _ (pow_nonneg H.h0 _) fun I _ => (H.digitMonomial_mem_and_coeffNormLe_one I).2.one_mul ?_)
  have h := (H.coeffNormLe_limitLift_sub_approxLift n (H.inUnitBall_pBasisCoeff hy I)).neg
  rw [neg_sub] at h
  refine (h.pow p).mono ?_
  rw [← pow_pow_succ]; exact pow_pow_le_pow_pow_of_le H.h0 H.h1 (one_lt_prime (p := p)) (Nat.le_succ n)

theorem IsApproxLift.coeffNormLe_limitLift_add_sub (n : ℕ) : ∀ y y', InUnitBall A y → InUnitBall A y' →
    CoeffNormLe (ε ^ (p ^ n)) (limitLift p A z zs φ₁ (y + y') - limitLift p A z zs φ₁ y - limitLift p A z zs φ₁ y') := by
  induction n with
  | zero =>
    intro y y' hy hy'
    rw [pow_zero, pow_one]
    have e : limitLift p A z zs φ₁ (y + y') - limitLift p A z zs φ₁ y - limitLift p A z zs φ₁ y' =
        (limitLift p A z zs φ₁ (y + y') - φ₁ (y + y')) - (limitLift p A z zs φ₁ y - φ₁ y) -
          (limitLift p A z zs φ₁ y' - φ₁ y') + (φ₁ (y + y') - φ₁ y - φ₁ y') := by ring
    rw [e]
    exact (((H.coeffNormLe_limitLift_sub_initialLift (hy.add hy')).sub (H.coeffNormLe_limitLift_sub_initialLift hy)).sub (H.coeffNormLe_limitLift_sub_initialLift hy')).add
      (H.isApproxHom.add y y' hy hy')
  | succ n ih =>
    intro y y' hy hy'
    rw [H.limitLift_eq_sum_digitMonomial_mul_pow (hy.add hy'), H.limitLift_eq_sum_digitMonomial_mul_pow hy, H.limitLift_eq_sum_digitMonomial_mul_pow hy', pBasisCoeff_add H.pb hy.1 hy'.1]
    have e : ∑ I, digitMonomial zs I * limitLift p A z zs φ₁ (pBasisCoeff p A z y I + pBasisCoeff p A z y' I) ^ p -
        ∑ I, digitMonomial zs I * limitLift p A z zs φ₁ (pBasisCoeff p A z y I) ^ p -
        ∑ I, digitMonomial zs I * limitLift p A z zs φ₁ (pBasisCoeff p A z y' I) ^ p = ∑ I, digitMonomial zs I *
          (limitLift p A z zs φ₁ (pBasisCoeff p A z y I + pBasisCoeff p A z y' I) - limitLift p A z zs φ₁ (pBasisCoeff p A z y I) -
            limitLift p A z zs φ₁ (pBasisCoeff p A z y' I)) ^ p := by
      simp_rw [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
    rw [e]
    refine coeffNormLe_sum _ _ (pow_nonneg H.h0 _) fun I _ => (H.digitMonomial_mem_and_coeffNormLe_one I).2.one_mul ?_
    rw [pow_pow_succ]
    exact (ih _ _ (H.inUnitBall_pBasisCoeff hy I) (H.inUnitBall_pBasisCoeff hy' I)).pow p

theorem IsApproxLift.limitLift_add {y y' : P} (hy : InUnitBall A y) (hy' : InUnitBall A y') :
    limitLift p A z zs φ₁ (y + y') = limitLift p A z zs φ₁ y + limitLift p A z zs φ₁ y' := by
  have := eq_zero_of_coeffNormLe_pow_pow H.h0 H.h1 (one_lt_prime (p := p)) fun n => H.coeffNormLe_limitLift_add_sub n y y' hy hy'
  rw [sub_sub, sub_eq_zero] at this; exact this

theorem IsApproxLift.limitLift_zero : limitLift p A z zs φ₁ 0 = 0 := by
  have := H.limitLift_add (InUnitBall.zero (A := A)) InUnitBall.zero
  rw [add_zero] at this
  simpa using this

theorem IsApproxLift.limitLift_sum {ι : Type*} (t : Finset ι) (f : ι → P) (hf : ∀ i ∈ t, InUnitBall A (f i)) :
    limitLift p A z zs φ₁ (∑ i ∈ t, f i) = ∑ i ∈ t, limitLift p A z zs φ₁ (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using H.limitLift_zero
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      H.limitLift_add (hf a (Finset.mem_insert_self a t))
        (InUnitBall.sum t f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem IsApproxLift.limitLift_evalMonomial_mul_pow (K : Fin s → Fin p) {x : P} (hx : InUnitBall A x) :
    limitLift p A z zs φ₁ (evalMonomial z K * x ^ p) = digitMonomial zs K * limitLift p A z zs φ₁ x ^ p := by
  rw [H.limitLift_eq_sum_digitMonomial_mul_pow ((inUnitBall_evalMonomial H.pb K).mul (hx.pow p)), pBasisCoeff_evalMonomial_mul_pow H.pb hx.1 K]
  rw [Finset.sum_eq_single K]
  · simp
  · intro I _ hI
    simp only [if_neg hI, H.limitLift_zero, zero_pow (Fact.out : p.Prime).ne_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ K) h

theorem IsApproxLift.coeffNormLe_limitLift_sub_C (n : ℕ) : ∀ c ∈ P₀, ‖c‖ ≤ 1 →
    CoeffNormLe (ε ^ (p ^ n)) (limitLift p A z zs φ₁ c - PowerSeries.C c) := by
  induction n with
  | zero =>
    intro c hc hc1
    rw [pow_zero, pow_one]
    have hU : InUnitBall A c := ⟨H.h0A hc, hc1⟩
    have e : limitLift p A z zs φ₁ c - PowerSeries.C c =
        (limitLift p A z zs φ₁ c - φ₁ c) + (φ₁ c - PowerSeries.C c) := by ring
    rw [e]
    exact (H.coeffNormLe_limitLift_sub_initialLift hU).add (isRestrictedSeriesLE_iff.1 (H.c c hc hc1)).2
  | succ n ih =>
    intro c hc hc1
    obtain ⟨c', hc', hcc⟩ := H.scal.1 c hc
    have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    have hc'1 : ‖c'‖ ≤ 1 := by
      rw [← pow_le_one_iff_of_nonneg (norm_nonneg c') hp0, ← norm_pow, hcc]; exact hc1
    have hU' : InUnitBall A c' := ⟨H.h0A hc', hc'1⟩
    have e1 : c = evalMonomial z (fun _ => (⟨0, by omega⟩ : Fin p)) * c' ^ p := by
      rw [evalMonomial_eq_digitMonomial, digitMonomial_zero, one_mul, hcc]
    have e2 : limitLift p A z zs φ₁ c = limitLift p A z zs φ₁ c' ^ p := by
      rw [e1, H.limitLift_evalMonomial_mul_pow _ hU', digitMonomial_zero, one_mul]
    rw [e2, ← hcc, map_pow, ← sub_pow_char, pow_pow_succ]
    exact (ih c' hc' hc'1).pow p

theorem IsApproxLift.limitLift_eq_C {c : P} (hc : c ∈ P₀) (hc1 : ‖c‖ ≤ 1) : limitLift p A z zs φ₁ c = PowerSeries.C c :=
  sub_eq_zero.1 (eq_zero_of_coeffNormLe_pow_pow H.h0 H.h1 (one_lt_prime (p := p)) fun n => H.coeffNormLe_limitLift_sub_C n c hc hc1)

theorem IsApproxLift.limitLift_one : limitLift p A z zs φ₁ 1 = 1 := by
  rw [H.limitLift_eq_C P₀.one_mem (by simp), map_one]

theorem IsApproxLift.limitLift_evalMonomial (E : Fin s → Fin p) : limitLift p A z zs φ₁ (evalMonomial z E) = digitMonomial zs E := by
  have := H.limitLift_evalMonomial_mul_pow E (InUnitBall.one (A := A))
  rwa [one_pow, mul_one, H.limitLift_one, one_pow, mul_one] at this

end
