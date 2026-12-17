import Desingularization.SemistableReduction.LevelSubgroups.TeichmullerLiftData
open scoped NNReal Topology
open Filter

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.TeichmullerLift
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AnalyticFrames

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ}

structure IsApproxHom (A : Subring P) (g : P → PowerSeries P) (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  bd : ∀ y, InUnitBall A y → CoeffsNormLE 1 (g y)
  add : ∀ y y', InUnitBall A y → InUnitBall A y' → CoeffsNormLE δ (g (y + y') - g y - g y')
  mul : ∀ y y', InUnitBall A y → InUnitBall A y' → CoeffsNormLE δ (g (y * y') - g y * g y')
  one : CoeffsNormLE δ (g 1 - 1)

section
variable {A : Subring P} {g : P → PowerSeries P} {δ : ℝ} (h : IsApproxHom A g δ)
include h

theorem IsApproxHom.map_zero : CoeffsNormLE δ (g 0) := by
  have := h.add 0 0 InUnitBall.zero InUnitBall.zero
  rw [add_zero, sub_self, zero_sub] at this
  simpa using this.neg

theorem IsApproxHom.map_sum_sub_sum {ι : Type*} (s : Finset ι) (t : ι → P) (ht : ∀ i ∈ s, InUnitBall A (t i)) :
    CoeffsNormLE δ (g (∑ i ∈ s, t i) - ∑ i ∈ s, g (t i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.map_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hs : InUnitBall A (∑ i ∈ s, t i) := InUnitBall.sum s t fun i hi => ht i (Finset.mem_insert_of_mem hi)
    have e : g (t a + ∑ i ∈ s, t i) - (g (t a) + ∑ i ∈ s, g (t i)) =
      (g (t a + ∑ i ∈ s, t i) - g (t a) - g (∑ i ∈ s, t i)) + (g (∑ i ∈ s, t i) - ∑ i ∈ s, g (t i)) := by ring
    rw [e]
    exact (h.add _ _ (ht a (Finset.mem_insert_self a s)) hs).add
      (ih fun i hi => ht i (Finset.mem_insert_of_mem hi))

theorem IsApproxHom.map_prod_sub_prod {ι : Type*} (s : Finset ι) (t : ι → P) (ht : ∀ i ∈ s, InUnitBall A (t i)) :
    CoeffsNormLE δ (g (∏ i ∈ s, t i) - ∏ i ∈ s, g (t i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hs : InUnitBall A (∏ i ∈ s, t i) := InUnitBall.prod s t fun i hi => ht i (Finset.mem_insert_of_mem hi)
    have hta := ht a (Finset.mem_insert_self a s)
    have e : g (t a * ∏ i ∈ s, t i) - g (t a) * ∏ i ∈ s, g (t i) =
      (g (t a * ∏ i ∈ s, t i) - g (t a) * g (∏ i ∈ s, t i)) +
        g (t a) * (g (∏ i ∈ s, t i) - ∏ i ∈ s, g (t i)) := by ring
    rw [e]
    exact (h.mul _ _ hta hs).add ((h.bd _ hta).mul_of_one_left (ih fun i hi => ht i (Finset.mem_insert_of_mem hi)))

theorem IsApproxHom.map_pow_sub_pow {y : P} (hy : InUnitBall A y) (n : ℕ) : CoeffsNormLE δ (g (y ^ n) - g y ^ n) := by
  simpa using h.map_prod_sub_prod (Finset.range n) (fun _ => y) fun _ _ => hy

theorem IsApproxHom.map_basisMonomial_mul_pow_sub {s : ℕ} {z : Fin s → P} {zs : Fin s → PowerSeries P} (hz : ∀ i, InUnitBall A (z i))
    (hzs : ∀ i, CoeffsNormLE 1 (zs i)) (hzz : ∀ i, CoeffsNormLE δ (g (z i) - zs i)) (I : Fin s → Fin p) {c : P}
    (hc : InUnitBall A c) : CoeffsNormLE δ (g (basisMonomial z I * c ^ p) - boundedMonomial zs I * g c ^ p) := by
  have hm : InUnitBall A (basisMonomial z I) := InUnitBall.prod _ _ fun i _ => (hz i).pow _
  have e : g (basisMonomial z I * c ^ p) - boundedMonomial zs I * g c ^ p =
      (g (basisMonomial z I * c ^ p) - g (basisMonomial z I) * g (c ^ p)) + (g (basisMonomial z I) * g (c ^ p) - boundedMonomial zs I * g c ^ p) := by
    ring
  rw [e]
  refine (h.mul _ _ hm (hc.pow p)).add (coeffsNormLE_mul_sub_mul (h.bd _ hm) (by simpa using (h.bd c hc).pow p) ?_ (h.map_pow_sub_pow hc p))
  have e2 : g (basisMonomial z I) - boundedMonomial zs I = (g (∏ i, z i ^ (I i : ℕ)) - ∏ i, g (z i ^ (I i : ℕ))) +
      (∏ i, g (z i ^ (I i : ℕ)) - ∏ i, zs i ^ (I i : ℕ)) := by
    rw [boundedMonomial, basisMonomial]; ring
  rw [e2]
  refine (h.map_prod_sub_prod _ _ fun i _ => (hz i).pow _).add (coeffsNormLE_prod_sub_prod _ _ _ h.nonneg (fun i _ => h.bd _ ((hz i).pow _))
    (fun i _ => by simpa using (hzs i).pow (I i : ℕ)) fun i _ => ?_)
  have e3 : g (z i ^ (I i : ℕ)) - zs i ^ (I i : ℕ) = (g (z i ^ (I i : ℕ)) - g (z i) ^ (I i : ℕ)) +
      (g (z i) ^ (I i : ℕ) - zs i ^ (I i : ℕ)) := by ring
  rw [e3]
  exact (h.map_pow_sub_pow (hz i) _).add (coeffsNormLE_pow_sub_pow h.nonneg (h.bd _ (hz i)) (hzs i) (hzz i) _)

end

noncomputable def liftApprox (p : ℕ) (A : Subring P) {s : ℕ} (z : Fin s → P) (zs : Fin s → PowerSeries P)
    (φ₁ : P → PowerSeries P) : ℕ → P → PowerSeries P
  | 0, y => φ₁ y
  | n + 1, y => ∑ I : Fin s → Fin p, boundedMonomial zs I * liftApprox p A z zs φ₁ n (pBasisCoeff p A z y I) ^ p

theorem liftApprox_zero (A : Subring P) {s : ℕ} (z : Fin s → P) (zs : Fin s → PowerSeries P)
    (φ₁ : P → PowerSeries P) (y : P) : liftApprox p A z zs φ₁ 0 y = φ₁ y := rfl

theorem liftApprox_succ (A : Subring P) {s : ℕ} (z : Fin s → P) (zs : Fin s → PowerSeries P)
    (φ₁ : P → PowerSeries P) (n : ℕ) (y : P) : liftApprox p A z zs φ₁ (n + 1) y =
      ∑ I : Fin s → Fin p, boundedMonomial zs I * liftApprox p A z zs φ₁ n (pBasisCoeff p A z y I) ^ p := rfl

theorem one_lt_of_prime [Fact p.Prime] : 1 < p := (Fact.out : p.Prime).one_lt

section
variable [CharP P p] [Fact p.Prime] {P₀ N : Subfield P} {A : Subring P} {s : ℕ} {z : Fin s → P}
  {zs : Fin s → PowerSeries P} {φ₁ : P → PowerSeries P} {ε : ℝ} (H : TeichmullerLiftHypotheses p P₀ N A z zs φ₁ ε)
include H

theorem TeichmullerLiftHypotheses.seriesGenerator_mem_and_coeffsNormLE_one (i : Fin s) : zs i ∈ restrictedSeries N ∧ CoeffsNormLE 1 (zs i) := isRestrictedGaussNormLE_iff.1 (H.zs i).1

theorem TeichmullerLiftHypotheses.boundedMonomial_mem_and_coeffsNormLE_one (I : Fin s → Fin p) : boundedMonomial zs I ∈ restrictedSeries N ∧ CoeffsNormLE 1 (boundedMonomial zs I) :=
  ⟨prod_mem fun i _ => pow_mem (H.seriesGenerator_mem_and_coeffsNormLE_one i).1 _, coeffsNormLE_one_prod _ _ fun i _ => by simpa using (H.seriesGenerator_mem_and_coeffsNormLE_one i).2.pow (I i : ℕ)⟩

theorem TeichmullerLiftHypotheses.inUnitBall_generator (i : Fin s) : InUnitBall A (z i) := ⟨(H.pb.1 i).1, (H.pb.1 i).2⟩

theorem TeichmullerLiftHypotheses.isApproxHom : IsApproxHom A φ₁ ε where
  nonneg := H.h0
  bd y hy := (isRestrictedGaussNormLE_iff.1 (H.a y hy.1 hy.2).1).2
  add y y' hy hy' := (isRestrictedGaussNormLE_iff.1 (H.b y hy.1 y' hy'.1 hy.2 hy'.2).1).2
  mul y y' hy hy' := (isRestrictedGaussNormLE_iff.1 (H.b y hy.1 y' hy'.1 hy.2 hy'.2).2).2
  one := by simpa using (isRestrictedGaussNormLE_iff.1 (H.c 1 P₀.one_mem (by simp))).2

theorem TeichmullerLiftHypotheses.inUnitBall_pBasisCoeff {y : P} (hy : InUnitBall A y) (I : Fin s → Fin p) : InUnitBall A (pBasisCoeff p A z y I) :=
  Desingularization.SemistableReduction.AnalyticFrames.TeichmullerLift.inUnitBall_pBasisCoeff H.pb hy I (Fact.out : p.Prime).ne_zero

theorem TeichmullerLiftHypotheses.liftApprox_mem_and_coeffsNormLE_one (n : ℕ) {y : P} (hy : InUnitBall A y) :
    liftApprox p A z zs φ₁ n y ∈ restrictedSeries N ∧ CoeffsNormLE 1 (liftApprox p A z zs φ₁ n y) := by
  induction n generalizing y with
  | zero => exact isRestrictedGaussNormLE_iff.1 (H.a y hy.1 hy.2).1
  | succ n ih =>
    rw [liftApprox_succ]
    exact ⟨sum_mem fun I _ => mul_mem (H.boundedMonomial_mem_and_coeffsNormLE_one I).1 (pow_mem (ih (H.inUnitBall_pBasisCoeff hy I)).1 _),
      coeffsNormLE_sum _ _ zero_le_one fun I _ => (H.boundedMonomial_mem_and_coeffsNormLE_one I).2.mul_of_one_left (by simpa using (ih (H.inUnitBall_pBasisCoeff hy I)).2.pow p)⟩

theorem TeichmullerLiftHypotheses.coeffsNormLE_liftApprox_succ_sub (n : ℕ) {y : P} (hy : InUnitBall A y) :
    CoeffsNormLE (ε ^ (p ^ n)) (liftApprox p A z zs φ₁ (n + 1) y - liftApprox p A z zs φ₁ n y) := by
  induction n generalizing y with
  | zero =>
    rw [pow_zero, pow_one, liftApprox_succ, liftApprox_zero]
    have hy2 : φ₁ y = φ₁ (∑ I, basisMonomial z I * pBasisCoeff p A z y I ^ p) := congrArg φ₁ (pBasisCoeff_mem_and_eq_sum H.pb hy.1).2
    have ht : ∀ I ∈ (Finset.univ : Finset (Fin s → Fin p)), InUnitBall A (basisMonomial z I * pBasisCoeff p A z y I ^ p) :=
      fun I _ => (inUnitBall_basisMonomial H.pb I).mul ((H.inUnitBall_pBasisCoeff hy I).pow p)
    rw [hy2]
    have e : ∑ I, boundedMonomial zs I * liftApprox p A z zs φ₁ 0 (pBasisCoeff p A z y I) ^ p - φ₁ (∑ I, basisMonomial z I * pBasisCoeff p A z y I ^ p) =
        -((φ₁ (∑ I, basisMonomial z I * pBasisCoeff p A z y I ^ p) - ∑ I, φ₁ (basisMonomial z I * pBasisCoeff p A z y I ^ p)) +
          ∑ I, (φ₁ (basisMonomial z I * pBasisCoeff p A z y I ^ p) - boundedMonomial zs I * φ₁ (pBasisCoeff p A z y I) ^ p)) := by
      rw [Finset.sum_sub_distrib]; simp only [liftApprox_zero]; ring
    rw [e]
    refine (H.isApproxHom.map_sum_sub_sum _ _ ht).add (coeffsNormLE_sum _ _ H.h0 fun I _ => ?_) |>.neg
    exact H.isApproxHom.map_basisMonomial_mul_pow_sub H.inUnitBall_generator (fun i => (H.seriesGenerator_mem_and_coeffsNormLE_one i).2) (fun i => (isRestrictedGaussNormLE_iff.1 (H.zs i).2.2).2) I (H.inUnitBall_pBasisCoeff hy I)
  | succ n ih =>
    rw [liftApprox_succ, liftApprox_succ (n := n), ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub, ← sub_pow_char]
    refine coeffsNormLE_sum _ _ (pow_nonneg H.h0 _) fun I _ => (H.boundedMonomial_mem_and_coeffsNormLE_one I).2.mul_of_one_left ?_
    rw [pow_pow_succ]
    exact (ih (H.inUnitBall_pBasisCoeff hy I)).pow p

end
