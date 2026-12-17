import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverBaseCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ToricChart
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isUnitIn_of_toFun_ne_zero (w : LocalSeminorm k K) {x : K} (hx : x ∈ w.R) (h : w.v x ≠ 0) : IsUnitIn w.R x := by
  by_contra hU
  exact h ((w.supp x hx).2 hU)

theorem toFun_inv (w : LocalSeminorm k K) {x : K} (hU : IsUnitIn w.R x) : w.v x⁻¹ = (w.v x)⁻¹ := by
  have h := w.mul x hU.1 x⁻¹ hU.2.2
  rw [mul_inv_cancel₀ hU.2.1, w.one] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

theorem toFun_pow (w : LocalSeminorm k K) {x : K} (hx : x ∈ w.R) (n : ℕ) : x ^ n ∈ w.R ∧ w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => exact ⟨by simp, by simp [w.one]⟩
  | succ n ih =>
    refine ⟨pow_mem hx _, ?_⟩
    rw [pow_succ, w.mul _ ih.1 _ hx, ih.2, pow_succ]

theorem toFun_zpow (w : LocalSeminorm k K) {x : K} (hU : IsUnitIn w.R x) (n : ℤ) :
    IsUnitIn w.R (x ^ n) ∧ w.v (x ^ n) = w.v x ^ n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simp only [zpow_natCast]
    obtain ⟨h1, h2⟩ := toFun_pow w hU.1 m
    refine ⟨⟨h1, pow_ne_zero _ hU.2.1, ?_⟩, h2⟩
    rw [← inv_pow]
    exact (toFun_pow w hU.2.2 m).1
  · simp only [zpow_neg, zpow_natCast]
    obtain ⟨h1, h2⟩ := toFun_pow w hU.2.2 m
    refine ⟨⟨by rw [← inv_pow]; exact h1, inv_ne_zero (pow_ne_zero _ hU.2.1), ?_⟩, ?_⟩
    · rw [inv_inv]
      exact (toFun_pow w hU.1 m).1
    · rw [← inv_pow, h2, toFun_inv w hU, inv_pow]

theorem toFun_prod_of_isUnitIn (w : LocalSeminorm k K) {ι : Type*} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, IsUnitIn w.R (f i)) :
    IsUnitIn w.R (∏ i ∈ s, f i) ∧ w.v (∏ i ∈ s, f i) = ∏ i ∈ s, w.v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⟨by simp, by simp, by simp⟩, by simp [w.one]⟩
  | insert a s ha ih =>
    have ih' := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfa := hf a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine ⟨⟨mul_mem hfa.1 ih'.1.1, mul_ne_zero hfa.2.1 ih'.1.2.1, ?_⟩, ?_⟩
    · rw [mul_inv]
      exact mul_mem hfa.2.2 ih'.1.2.2
    · rw [w.mul _ hfa.1 _ ih'.1.1, ih'.2]

theorem toFun_prod_zpow_of_isUnitIn (w : LocalSeminorm k K) {ι : Type*} (s : Finset ι) (f : ι → K) (a : ι → ℤ)
    (hf : ∀ i ∈ s, IsUnitIn w.R (f i)) :
    IsUnitIn w.R (∏ i ∈ s, f i ^ a i) ∧ w.v (∏ i ∈ s, f i ^ a i) = ∏ i ∈ s, w.v (f i) ^ a i := by
  have h := toFun_prod_of_isUnitIn w s (fun i => f i ^ a i) fun i hi => (toFun_zpow w (hf i hi) (a i)).1
  exact ⟨h.1, h.2.trans (Finset.prod_congr rfl fun i hi => (toFun_zpow w (hf i hi) (a i)).2)⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm
