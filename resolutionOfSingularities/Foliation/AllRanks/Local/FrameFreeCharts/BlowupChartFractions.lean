import Foliation.Curves.GlobalStep.PointOfNormalizedBlowup

namespace Foliation.AllRanks.Local.FrameFreeCharts
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Polynomial

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_mul_pow_mem_of_mem_adjoin_div (R0 : Subalgebra k K) {I : Set K} (hI : I ⊆ R0) {j : K} (hj : j ∈ R0) (hj0 : j ≠ 0)
    {b : K} (hb : b ∈ Algebra.adjoin k ((R0 : Set K) ∪ (fun f => f / j) '' I)) :
    ∃ m : ℕ, b * j ^ m ∈ R0 := by
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨f, hf, rfl⟩
    · exact ⟨0, by simpa using hx⟩
    · exact ⟨1, by rw [pow_one, div_mul_cancel₀ _ hj0]; exact hI hf⟩
  | algebraMap c => exact ⟨0, by simpa using R0.algebraMap_mem c⟩
  | add x y _ _ hx hy =>
    obtain ⟨m1, h1⟩ := hx
    obtain ⟨m2, h2⟩ := hy
    refine ⟨m1 + m2, ?_⟩
    have : (x + y) * j ^ (m1 + m2) = (x * j ^ m1) * j ^ m2 + (y * j ^ m2) * j ^ m1 := by ring
    rw [this]
    exact R0.add_mem (R0.mul_mem h1 (R0.pow_mem hj _)) (R0.mul_mem h2 (R0.pow_mem hj _))
  | mul x y _ _ hx hy =>
    obtain ⟨m1, h1⟩ := hx
    obtain ⟨m2, h2⟩ := hy
    refine ⟨m1 + m2, ?_⟩
    have : (x * y) * j ^ (m1 + m2) = (x * j ^ m1) * (y * j ^ m2) := by ring
    rw [this]; exact R0.mul_mem h1 h2

theorem exists_mul_pow_mem_of_mem_normalize (R0 : Subalgebra k K) (hN : IsNormal R0) {I : Set K} (hI : I ⊆ R0) {j : K} (hj : j ∈ R0)
    (hj0 : j ≠ 0) {z : K} (hz : z ∈ normalization (Algebra.adjoin k ((R0 : Set K) ∪ (fun f => f / j) '' I))) :
    ∃ m : ℕ, z * j ^ m ∈ R0 := by
  classical
  set B := Algebra.adjoin k ((R0 : Set K) ∪ (fun f => f / j) '' I) with hB
  obtain ⟨p, hpm, hpz⟩ := Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_normalization_iff.1 hz
  set pK : K[X] := p.map (algebraMap B K) with hpK
  have hpKm : pK.Monic := hpm.map _
  have hpKz : pK.eval z = 0 := by rw [hpK, eval_map]; exact hpz
  have hcB : ∀ i, pK.coeff i ∈ B := fun i => by
    rw [hpK, coeff_map]; exact (p.coeff i).2
  choose mc hmc using fun i => exists_mul_pow_mem_of_mem_adjoin_div R0 hI hj hj0 (hcB i)
  set d := pK.natDegree
  set m := ∑ i ∈ Finset.range (d + 1), mc i
  have hmle : ∀ i ≤ d, mc i ≤ m := fun i hi =>
    Finset.single_le_sum (f := mc) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  set q := pK.scaleRoots (j ^ m)
  refine ⟨m, Curves.GlobalStep.mem_of_monic_root_of_normal hN q ?_ ?_ ?_⟩
  ·
    unfold Monic leadingCoeff
    rw [natDegree_scaleRoots, coeff_scaleRoots, Nat.sub_self, pow_zero, mul_one]
    exact hpKm.coeff_natDegree
  · intro i
    rw [coeff_scaleRoots]
    rcases lt_trichotomy i d with hi | rfl | hi
    · have h1 : mc i ≤ m * (d - i) := by
        have := hmle i hi.le
        have h2 : 1 ≤ d - i := by omega
        calc mc i ≤ m := this
          _ = m * 1 := (mul_one m).symm
          _ ≤ m * (d - i) := Nat.mul_le_mul_left m h2
      have : pK.coeff i * (j ^ m) ^ (d - i) = (pK.coeff i * j ^ mc i) * j ^ (m * (d - i) - mc i) := by
        rw [← pow_mul, mul_assoc, ← pow_add, Nat.add_sub_cancel' h1]
      rw [this]; exact R0.mul_mem (hmc i) (R0.pow_mem hj _)
    · rw [Nat.sub_self, pow_zero, mul_one, hpKm.coeff_natDegree]; exact R0.one_mem
    · rw [coeff_eq_zero_of_natDegree_lt hi, zero_mul]; exact R0.zero_mem
  · rw [mul_comm z, scaleRoots_eval_mul, hpKz, mul_zero]

end Foliation.AllRanks.Local.FrameFreeCharts
