import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.BoundedByOneSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightedLeadingTerm
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

lemma exists_pow_mul_mem_of_isIntegral (S : Subalgebra vk.integer K) (hS : IsNormal S) {j : K} (hj : j ∈ S) (A₀ : Subalgebra vk.integer K)
    (hA : A₀ ≤ awaySubalgebra S hj) {x : K} (hx : IsIntegral A₀ x) : ∃ N : ℕ, j ^ N * x ∈ S := by
  classical
  obtain ⟨p, hpm, hpx⟩ := hx
  set q : Polynomial K := p.map (algebraMap A₀ K) with hqdef
  have hq : q.Monic := hpm.map _
  have hqx : Polynomial.aeval x q = 0 := by
    rw [Polynomial.coe_aeval_eq_eval, hqdef, Polynomial.eval_map]; exact hpx
  have hc : ∀ i, ∃ n : ℕ, j ^ n * q.coeff i ∈ S := fun i => by
    rw [hqdef, Polynomial.coeff_map]; exact hA (p.coeff i).2
  choose nf hnf using hc
  set N := ∑ i ∈ Finset.range (q.natDegree + 1), nf i with hNdef
  have hN : ∀ i < q.natDegree, nf i ≤ N := fun i hi =>
    Finset.single_le_sum (f := nf) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  set q' := Polynomial.scaleRoots q (j ^ N) with hq'def
  have hq' : q'.Monic := (Polynomial.monic_scaleRoots_iff _).mpr hq
  have hq'x : Polynomial.aeval (j ^ N * x) q' = 0 := by
    have := Polynomial.scaleRoots_aeval_eq_zero (r := j ^ N) hqx
    simpa using this
  have hcoef : ∀ i, q'.coeff i ∈ S := by
    intro i
    rw [hq'def, Polynomial.coeff_scaleRoots]
    rcases lt_or_ge i q.natDegree with hi | hi
    · rw [← pow_mul, mul_comm (q.coeff i)]
      exact pow_mul_mem_of_le S hj (hnf i) (le_trans (hN i hi) (Nat.le_mul_of_pos_right N (by omega)))
    · rw [Nat.sub_eq_zero_of_le hi, pow_zero, mul_one]
      rcases eq_or_lt_of_le hi with h | h
      · rw [← h, hq.coeff_natDegree]; exact one_mem _
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]; exact zero_mem _
  have hlift : q' ∈ Polynomial.lifts (algebraMap S K) :=
    (Polynomial.lifts_iff_coeff_lifts _).mpr fun n => ⟨⟨_, hcoef n⟩, rfl⟩
  obtain ⟨q'', hmap, -, hmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hq'
  refine ⟨N, hS _ ⟨q'', hmon, ?_⟩⟩
  rw [← Polynomial.eval_map, hmap, ← Polynomial.coe_aeval_eq_eval]
  exact hq'x

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightedLeadingTerm
