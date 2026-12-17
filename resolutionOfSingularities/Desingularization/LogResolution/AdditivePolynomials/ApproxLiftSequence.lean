import Desingularization.LogResolution.AdditivePolynomials.ApproxLift
open scoped NNReal Topology
open Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.PBasisDigits
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ}

structure IsApproxHom (A : Subring P) (g : P → PowerSeries P) (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  bd : ∀ y, InUnitBall A y → CoeffNormLe 1 (g y)
  add : ∀ y y', InUnitBall A y → InUnitBall A y' → CoeffNormLe δ (g (y + y') - g y - g y')
  mul : ∀ y y', InUnitBall A y → InUnitBall A y' → CoeffNormLe δ (g (y * y') - g y * g y')
  one : CoeffNormLe δ (g 1 - 1)

section
variable {A : Subring P} {g : P → PowerSeries P} {δ : ℝ} (h : IsApproxHom A g δ)
include h

theorem IsApproxHom.coeffNormLe_map_zero : CoeffNormLe δ (g 0) := by
  have := h.add 0 0 InUnitBall.zero InUnitBall.zero
  rw [add_zero, sub_self, zero_sub] at this
  simpa using this.neg

theorem IsApproxHom.coeffNormLe_map_sum_sub_sum {ι : Type*} (s : Finset ι) (t : ι → P) (ht : ∀ i ∈ s, InUnitBall A (t i)) :
    CoeffNormLe δ (g (∑ i ∈ s, t i) - ∑ i ∈ s, g (t i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.coeffNormLe_map_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hs : InUnitBall A (∑ i ∈ s, t i) := InUnitBall.sum s t fun i hi => ht i (Finset.mem_insert_of_mem hi)
    have e : g (t a + ∑ i ∈ s, t i) - (g (t a) + ∑ i ∈ s, g (t i)) =
      (g (t a + ∑ i ∈ s, t i) - g (t a) - g (∑ i ∈ s, t i)) + (g (∑ i ∈ s, t i) - ∑ i ∈ s, g (t i)) := by ring
    rw [e]
    exact (h.add _ _ (ht a (Finset.mem_insert_self a s)) hs).add
      (ih fun i hi => ht i (Finset.mem_insert_of_mem hi))

theorem IsApproxHom.coeffNormLe_map_prod_sub_prod {ι : Type*} (s : Finset ι) (t : ι → P) (ht : ∀ i ∈ s, InUnitBall A (t i)) :
    CoeffNormLe δ (g (∏ i ∈ s, t i) - ∏ i ∈ s, g (t i)) := by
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
    exact (h.mul _ _ hta hs).add ((h.bd _ hta).one_mul (ih fun i hi => ht i (Finset.mem_insert_of_mem hi)))

theorem IsApproxHom.coeffNormLe_map_pow_sub_pow {y : P} (hy : InUnitBall A y) (n : ℕ) : CoeffNormLe δ (g (y ^ n) - g y ^ n) := by
  simpa using h.coeffNormLe_map_prod_sub_prod (Finset.range n) (fun _ => y) fun _ _ => hy

theorem IsApproxHom.coeffNormLe_map_evalMonomial_mul_pow_sub {s : ℕ} {z : Fin s → P} {zs : Fin s → PowerSeries P} (hz : ∀ i, InUnitBall A (z i))
    (hzs : ∀ i, CoeffNormLe 1 (zs i)) (hzz : ∀ i, CoeffNormLe δ (g (z i) - zs i)) (I : Fin s → Fin p) {c : P}
    (hc : InUnitBall A c) : CoeffNormLe δ (g (evalMonomial z I * c ^ p) - digitMonomial zs I * g c ^ p) := by
  have hm : InUnitBall A (evalMonomial z I) := InUnitBall.prod _ _ fun i _ => (hz i).pow _
  have e : g (evalMonomial z I * c ^ p) - digitMonomial zs I * g c ^ p =
      (g (evalMonomial z I * c ^ p) - g (evalMonomial z I) * g (c ^ p)) + (g (evalMonomial z I) * g (c ^ p) - digitMonomial zs I * g c ^ p) := by
    ring
  rw [e]
  refine (h.mul _ _ hm (hc.pow p)).add (coeffNormLe_mul_sub (h.bd _ hm) (by simpa using (h.bd c hc).pow p) ?_ (h.coeffNormLe_map_pow_sub_pow hc p))
  have e2 : g (evalMonomial z I) - digitMonomial zs I = (g (∏ i, z i ^ (I i : ℕ)) - ∏ i, g (z i ^ (I i : ℕ))) +
      (∏ i, g (z i ^ (I i : ℕ)) - ∏ i, zs i ^ (I i : ℕ)) := by
    rw [digitMonomial, evalMonomial]; ring
  rw [e2]
  refine (h.coeffNormLe_map_prod_sub_prod _ _ fun i _ => (hz i).pow _).add (coeffNormLe_prod_sub _ _ _ h.nonneg (fun i _ => h.bd _ ((hz i).pow _))
    (fun i _ => by simpa using (hzs i).pow (I i : ℕ)) fun i _ => ?_)
  have e3 : g (z i ^ (I i : ℕ)) - zs i ^ (I i : ℕ) = (g (z i ^ (I i : ℕ)) - g (z i) ^ (I i : ℕ)) +
      (g (z i) ^ (I i : ℕ) - zs i ^ (I i : ℕ)) := by ring
  rw [e3]
  exact (h.coeffNormLe_map_pow_sub_pow (hz i) _).add (coeffNormLe_pow_sub h.nonneg (h.bd _ (hz i)) (hzs i) (hzz i) _)

end

noncomputable def approxLift (p : ℕ) (A : Subring P) {s : ℕ} (z : Fin s → P) (zs : Fin s → PowerSeries P)
    (φ₁ : P → PowerSeries P) : ℕ → P → PowerSeries P
  | 0, y => φ₁ y
  | n + 1, y => ∑ I : Fin s → Fin p, digitMonomial zs I * approxLift p A z zs φ₁ n (pBasisCoeff p A z y I) ^ p

theorem approxLift_zero (A : Subring P) {s : ℕ} (z : Fin s → P) (zs : Fin s → PowerSeries P)
    (φ₁ : P → PowerSeries P) (y : P) : approxLift p A z zs φ₁ 0 y = φ₁ y := rfl

theorem approxLift_succ (A : Subring P) {s : ℕ} (z : Fin s → P) (zs : Fin s → PowerSeries P)
    (φ₁ : P → PowerSeries P) (n : ℕ) (y : P) : approxLift p A z zs φ₁ (n + 1) y =
      ∑ I : Fin s → Fin p, digitMonomial zs I * approxLift p A z zs φ₁ n (pBasisCoeff p A z y I) ^ p := rfl

theorem one_lt_prime [Fact p.Prime] : 1 < p := (Fact.out : p.Prime).one_lt

section
variable [CharP P p] [Fact p.Prime] {P₀ N : Subfield P} {A : Subring P} {s : ℕ} {z : Fin s → P}
  {zs : Fin s → PowerSeries P} {φ₁ : P → PowerSeries P} {ε : ℝ} (H : IsApproxLift p P₀ N A z zs φ₁ ε)
include H

theorem IsApproxLift.seriesBasis_mem_and_coeffNormLe_one (i : Fin s) : zs i ∈ restrictedSubring N ∧ CoeffNormLe 1 (zs i) := isRestrictedSeriesLE_iff.1 (H.zs i).1

theorem IsApproxLift.digitMonomial_mem_and_coeffNormLe_one (I : Fin s → Fin p) : digitMonomial zs I ∈ restrictedSubring N ∧ CoeffNormLe 1 (digitMonomial zs I) :=
  ⟨prod_mem fun i _ => pow_mem (H.seriesBasis_mem_and_coeffNormLe_one i).1 _, coeffNormLe_one_prod _ _ fun i _ => by simpa using (H.seriesBasis_mem_and_coeffNormLe_one i).2.pow (I i : ℕ)⟩

theorem IsApproxLift.inUnitBall_basis (i : Fin s) : InUnitBall A (z i) := ⟨(H.pb.1 i).1, (H.pb.1 i).2⟩

theorem IsApproxLift.isApproxHom : IsApproxHom A φ₁ ε where
  nonneg := H.h0
  bd y hy := (isRestrictedSeriesLE_iff.1 (H.a y hy.1 hy.2).1).2
  add y y' hy hy' := (isRestrictedSeriesLE_iff.1 (H.b y hy.1 y' hy'.1 hy.2 hy'.2).1).2
  mul y y' hy hy' := (isRestrictedSeriesLE_iff.1 (H.b y hy.1 y' hy'.1 hy.2 hy'.2).2).2
  one := by simpa using (isRestrictedSeriesLE_iff.1 (H.c 1 P₀.one_mem (by simp))).2

theorem IsApproxLift.inUnitBall_pBasisCoeff {y : P} (hy : InUnitBall A y) (I : Fin s → Fin p) : InUnitBall A (pBasisCoeff p A z y I) :=
  Desingularization.LogResolution.AnalyticFrames.PBasisDigits.inUnitBall_pBasisCoeff H.pb hy I (Fact.out : p.Prime).ne_zero

theorem IsApproxLift.approxLift_mem_and_coeffNormLe_one (n : ℕ) {y : P} (hy : InUnitBall A y) :
    approxLift p A z zs φ₁ n y ∈ restrictedSubring N ∧ CoeffNormLe 1 (approxLift p A z zs φ₁ n y) := by
  induction n generalizing y with
  | zero => exact isRestrictedSeriesLE_iff.1 (H.a y hy.1 hy.2).1
  | succ n ih =>
    rw [approxLift_succ]
    exact ⟨sum_mem fun I _ => mul_mem (H.digitMonomial_mem_and_coeffNormLe_one I).1 (pow_mem (ih (H.inUnitBall_pBasisCoeff hy I)).1 _),
      coeffNormLe_sum _ _ zero_le_one fun I _ => (H.digitMonomial_mem_and_coeffNormLe_one I).2.one_mul (by simpa using (ih (H.inUnitBall_pBasisCoeff hy I)).2.pow p)⟩

theorem IsApproxLift.coeffNormLe_approxLift_succ_sub (n : ℕ) {y : P} (hy : InUnitBall A y) :
    CoeffNormLe (ε ^ (p ^ n)) (approxLift p A z zs φ₁ (n + 1) y - approxLift p A z zs φ₁ n y) := by
  induction n generalizing y with
  | zero =>
    rw [pow_zero, pow_one, approxLift_succ, approxLift_zero]
    have hy2 : φ₁ y = φ₁ (∑ I, evalMonomial z I * pBasisCoeff p A z y I ^ p) := congrArg φ₁ (pBasisCoeff_mem_and_eq_sum H.pb hy.1).2
    have ht : ∀ I ∈ (Finset.univ : Finset (Fin s → Fin p)), InUnitBall A (evalMonomial z I * pBasisCoeff p A z y I ^ p) :=
      fun I _ => (inUnitBall_evalMonomial H.pb I).mul ((H.inUnitBall_pBasisCoeff hy I).pow p)
    rw [hy2]
    have e : ∑ I, digitMonomial zs I * approxLift p A z zs φ₁ 0 (pBasisCoeff p A z y I) ^ p - φ₁ (∑ I, evalMonomial z I * pBasisCoeff p A z y I ^ p) =
        -((φ₁ (∑ I, evalMonomial z I * pBasisCoeff p A z y I ^ p) - ∑ I, φ₁ (evalMonomial z I * pBasisCoeff p A z y I ^ p)) +
          ∑ I, (φ₁ (evalMonomial z I * pBasisCoeff p A z y I ^ p) - digitMonomial zs I * φ₁ (pBasisCoeff p A z y I) ^ p)) := by
      rw [Finset.sum_sub_distrib]; simp only [approxLift_zero]; ring
    rw [e]
    refine (H.isApproxHom.coeffNormLe_map_sum_sub_sum _ _ ht).add (coeffNormLe_sum _ _ H.h0 fun I _ => ?_) |>.neg
    exact H.isApproxHom.coeffNormLe_map_evalMonomial_mul_pow_sub H.inUnitBall_basis (fun i => (H.seriesBasis_mem_and_coeffNormLe_one i).2) (fun i => (isRestrictedSeriesLE_iff.1 (H.zs i).2.2).2) I (H.inUnitBall_pBasisCoeff hy I)
  | succ n ih =>
    rw [approxLift_succ, approxLift_succ (n := n), ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub, ← sub_pow_char]
    refine coeffNormLe_sum _ _ (pow_nonneg H.h0 _) fun I _ => (H.digitMonomial_mem_and_coeffNormLe_one I).2.one_mul ?_
    rw [pow_pow_succ]
    exact (ih (H.inUnitBall_pBasisCoeff hy I)).pow p

end
