import Desingularization.SemistableReduction.LevelSubgroups.TeichmullerApproximations
open scoped NNReal Topology
open Filter

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.TeichmullerLift
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AnalyticFrames

variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}

noncomputable def liftLimit (p : ℕ) (A : Subring P) {s : ℕ} (z : Fin s → P) (zs : Fin s → PowerSeries P)
    (φ₁ : P → PowerSeries P) (y : P) : PowerSeries P := coeffLimit fun n => liftApprox p A z zs φ₁ n y

section
variable [CharP P p] [Fact p.Prime] {P₀ N : Subfield P} {A : Subring P} {s : ℕ} {z : Fin s → P}
  {zs : Fin s → PowerSeries P} {φ₁ : P → PowerSeries P} {ε : ℝ} (H : TeichmullerLiftHypotheses p P₀ N A z zs φ₁ ε)
include H

theorem TeichmullerLiftHypotheses.liftLimit_mem_restrictedSeries {y : P} (hy : InUnitBall A y) : liftLimit p A z zs φ₁ y ∈ restrictedSeries N :=
  coeffLimit_mem_restrictedSeries H.h0 H.h1 (one_lt_of_prime (p := p)) H.hN (fun n => H.coeffsNormLE_liftApprox_succ_sub n hy) fun n => (H.liftApprox_mem_and_coeffsNormLE_one n hy).1

theorem TeichmullerLiftHypotheses.coeffsNormLE_liftLimit_sub_liftApprox (n : ℕ) {y : P} (hy : InUnitBall A y) :
    CoeffsNormLE (ε ^ (p ^ n)) (liftLimit p A z zs φ₁ y - liftApprox p A z zs φ₁ n y) :=
  coeffsNormLE_coeffLimit_sub H.h0 H.h1 (one_lt_of_prime (p := p)) (fun n => H.coeffsNormLE_liftApprox_succ_sub n hy) n

theorem TeichmullerLiftHypotheses.coeffsNormLE_liftLimit_sub_initial {y : P} (hy : InUnitBall A y) : CoeffsNormLE ε (liftLimit p A z zs φ₁ y - φ₁ y) := by
  simpa [liftApprox_zero] using H.coeffsNormLE_liftLimit_sub_liftApprox 0 hy

theorem TeichmullerLiftHypotheses.coeffsNormLE_one_liftLimit {y : P} (hy : InUnitBall A y) : CoeffsNormLE 1 (liftLimit p A z zs φ₁ y) := by
  have e : liftLimit p A z zs φ₁ y = (liftLimit p A z zs φ₁ y - φ₁ y) + φ₁ y := by ring
  rw [e]
  exact ((H.coeffsNormLE_liftLimit_sub_initial hy).mono H.h1.le).add (H.isApproxHom.bd y hy)

theorem TeichmullerLiftHypotheses.liftLimit_eq_sum_pBasisCoeff {y : P} (hy : InUnitBall A y) :
    liftLimit p A z zs φ₁ y = ∑ I, boundedMonomial zs I * liftLimit p A z zs φ₁ (pBasisCoeff p A z y I) ^ p := by
  refine sub_eq_zero.1 (eq_zero_of_forall_coeffsNormLE H.h0 H.h1 (one_lt_of_prime (p := p)) fun n => ?_)
  have e : liftLimit p A z zs φ₁ y - ∑ I, boundedMonomial zs I * liftLimit p A z zs φ₁ (pBasisCoeff p A z y I) ^ p =
      (liftLimit p A z zs φ₁ y - liftApprox p A z zs φ₁ (n + 1) y) +
      ∑ I, boundedMonomial zs I * (liftApprox p A z zs φ₁ n (pBasisCoeff p A z y I) - liftLimit p A z zs φ₁ (pBasisCoeff p A z y I)) ^ p := by
    rw [liftApprox_succ]; simp_rw [sub_pow_char, mul_sub]; rw [Finset.sum_sub_distrib]; ring
  rw [e]
  refine ((H.coeffsNormLE_liftLimit_sub_liftApprox (n + 1) hy).mono (pow_pow_le_pow_pow_of_le H.h0 H.h1 (one_lt_of_prime (p := p)) (Nat.le_succ n))).add
    (coeffsNormLE_sum _ _ (pow_nonneg H.h0 _) fun I _ => (H.boundedMonomial_mem_and_coeffsNormLE_one I).2.mul_of_one_left ?_)
  have h := (H.coeffsNormLE_liftLimit_sub_liftApprox n (H.inUnitBall_pBasisCoeff hy I)).neg
  rw [neg_sub] at h
  refine (h.pow p).mono ?_
  rw [← pow_pow_succ]; exact pow_pow_le_pow_pow_of_le H.h0 H.h1 (one_lt_of_prime (p := p)) (Nat.le_succ n)

theorem TeichmullerLiftHypotheses.coeffsNormLE_liftLimit_add_sub (n : ℕ) : ∀ y y', InUnitBall A y → InUnitBall A y' →
    CoeffsNormLE (ε ^ (p ^ n)) (liftLimit p A z zs φ₁ (y + y') - liftLimit p A z zs φ₁ y - liftLimit p A z zs φ₁ y') := by
  induction n with
  | zero =>
    intro y y' hy hy'
    rw [pow_zero, pow_one]
    have e : liftLimit p A z zs φ₁ (y + y') - liftLimit p A z zs φ₁ y - liftLimit p A z zs φ₁ y' =
        (liftLimit p A z zs φ₁ (y + y') - φ₁ (y + y')) - (liftLimit p A z zs φ₁ y - φ₁ y) -
          (liftLimit p A z zs φ₁ y' - φ₁ y') + (φ₁ (y + y') - φ₁ y - φ₁ y') := by ring
    rw [e]
    exact (((H.coeffsNormLE_liftLimit_sub_initial (hy.add hy')).sub (H.coeffsNormLE_liftLimit_sub_initial hy)).sub (H.coeffsNormLE_liftLimit_sub_initial hy')).add
      (H.isApproxHom.add y y' hy hy')
  | succ n ih =>
    intro y y' hy hy'
    rw [H.liftLimit_eq_sum_pBasisCoeff (hy.add hy'), H.liftLimit_eq_sum_pBasisCoeff hy, H.liftLimit_eq_sum_pBasisCoeff hy', pBasisCoeff_add H.pb hy.1 hy'.1]
    have e : ∑ I, boundedMonomial zs I * liftLimit p A z zs φ₁ (pBasisCoeff p A z y I + pBasisCoeff p A z y' I) ^ p -
        ∑ I, boundedMonomial zs I * liftLimit p A z zs φ₁ (pBasisCoeff p A z y I) ^ p -
        ∑ I, boundedMonomial zs I * liftLimit p A z zs φ₁ (pBasisCoeff p A z y' I) ^ p = ∑ I, boundedMonomial zs I *
          (liftLimit p A z zs φ₁ (pBasisCoeff p A z y I + pBasisCoeff p A z y' I) - liftLimit p A z zs φ₁ (pBasisCoeff p A z y I) -
            liftLimit p A z zs φ₁ (pBasisCoeff p A z y' I)) ^ p := by
      simp_rw [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
    rw [e]
    refine coeffsNormLE_sum _ _ (pow_nonneg H.h0 _) fun I _ => (H.boundedMonomial_mem_and_coeffsNormLE_one I).2.mul_of_one_left ?_
    rw [pow_pow_succ]
    exact (ih _ _ (H.inUnitBall_pBasisCoeff hy I) (H.inUnitBall_pBasisCoeff hy' I)).pow p

theorem TeichmullerLiftHypotheses.liftLimit_add {y y' : P} (hy : InUnitBall A y) (hy' : InUnitBall A y') :
    liftLimit p A z zs φ₁ (y + y') = liftLimit p A z zs φ₁ y + liftLimit p A z zs φ₁ y' := by
  have := eq_zero_of_forall_coeffsNormLE H.h0 H.h1 (one_lt_of_prime (p := p)) fun n => H.coeffsNormLE_liftLimit_add_sub n y y' hy hy'
  rw [sub_sub, sub_eq_zero] at this; exact this

theorem TeichmullerLiftHypotheses.liftLimit_zero : liftLimit p A z zs φ₁ 0 = 0 := by
  have := H.liftLimit_add (InUnitBall.zero (A := A)) InUnitBall.zero
  rw [add_zero] at this
  simpa using this

theorem TeichmullerLiftHypotheses.liftLimit_sum {ι : Type*} (t : Finset ι) (f : ι → P) (hf : ∀ i ∈ t, InUnitBall A (f i)) :
    liftLimit p A z zs φ₁ (∑ i ∈ t, f i) = ∑ i ∈ t, liftLimit p A z zs φ₁ (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using H.liftLimit_zero
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      H.liftLimit_add (hf a (Finset.mem_insert_self a t))
        (InUnitBall.sum t f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem TeichmullerLiftHypotheses.liftLimit_basisMonomial_mul_pow (K : Fin s → Fin p) {x : P} (hx : InUnitBall A x) :
    liftLimit p A z zs φ₁ (basisMonomial z K * x ^ p) = boundedMonomial zs K * liftLimit p A z zs φ₁ x ^ p := by
  rw [H.liftLimit_eq_sum_pBasisCoeff ((inUnitBall_basisMonomial H.pb K).mul (hx.pow p)), pBasisCoeff_basisMonomial_mul_pow H.pb hx.1 K]
  rw [Finset.sum_eq_single K]
  · simp
  · intro I _ hI
    simp only [if_neg hI, H.liftLimit_zero, zero_pow (Fact.out : p.Prime).ne_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ K) h

theorem TeichmullerLiftHypotheses.coeffsNormLE_liftLimit_const_sub_C (n : ℕ) : ∀ c ∈ P₀, ‖c‖ ≤ 1 →
    CoeffsNormLE (ε ^ (p ^ n)) (liftLimit p A z zs φ₁ c - PowerSeries.C c) := by
  induction n with
  | zero =>
    intro c hc hc1
    rw [pow_zero, pow_one]
    have hU : InUnitBall A c := ⟨H.h0A hc, hc1⟩
    have e : liftLimit p A z zs φ₁ c - PowerSeries.C c =
        (liftLimit p A z zs φ₁ c - φ₁ c) + (φ₁ c - PowerSeries.C c) := by ring
    rw [e]
    exact (H.coeffsNormLE_liftLimit_sub_initial hU).add (isRestrictedGaussNormLE_iff.1 (H.c c hc hc1)).2
  | succ n ih =>
    intro c hc hc1
    obtain ⟨c', hc', hcc⟩ := H.scal.1 c hc
    have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    have hc'1 : ‖c'‖ ≤ 1 := by
      rw [← pow_le_one_iff_of_nonneg (norm_nonneg c') hp0, ← norm_pow, hcc]; exact hc1
    have hU' : InUnitBall A c' := ⟨H.h0A hc', hc'1⟩
    have e1 : c = basisMonomial z (fun _ => (⟨0, by omega⟩ : Fin p)) * c' ^ p := by
      rw [basisMonomial_eq_boundedMonomial, boundedMonomial_zero, one_mul, hcc]
    have e2 : liftLimit p A z zs φ₁ c = liftLimit p A z zs φ₁ c' ^ p := by
      rw [e1, H.liftLimit_basisMonomial_mul_pow _ hU', boundedMonomial_zero, one_mul]
    rw [e2, ← hcc, map_pow, ← sub_pow_char, pow_pow_succ]
    exact (ih c' hc' hc'1).pow p

theorem TeichmullerLiftHypotheses.liftLimit_const {c : P} (hc : c ∈ P₀) (hc1 : ‖c‖ ≤ 1) : liftLimit p A z zs φ₁ c = PowerSeries.C c :=
  sub_eq_zero.1 (eq_zero_of_forall_coeffsNormLE H.h0 H.h1 (one_lt_of_prime (p := p)) fun n => H.coeffsNormLE_liftLimit_const_sub_C n c hc hc1)

theorem TeichmullerLiftHypotheses.liftLimit_one : liftLimit p A z zs φ₁ 1 = 1 := by
  rw [H.liftLimit_const P₀.one_mem (by simp), map_one]

theorem TeichmullerLiftHypotheses.liftLimit_basisMonomial (E : Fin s → Fin p) : liftLimit p A z zs φ₁ (basisMonomial z E) = boundedMonomial zs E := by
  have := H.liftLimit_basisMonomial_mul_pow E (InUnitBall.one (A := A))
  rwa [one_pow, mul_one, H.liftLimit_one, one_pow, mul_one] at this

end
