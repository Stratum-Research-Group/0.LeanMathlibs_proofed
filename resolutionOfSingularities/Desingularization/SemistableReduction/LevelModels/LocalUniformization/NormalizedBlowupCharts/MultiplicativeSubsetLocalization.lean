import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.GaussPointCubeHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.PrincipalCenterOnModel
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsCenterOfGaussPointOnCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

structure IsMultiplicativeNonzeroSubset (E : Subalgebra vk.integer K) (M : Set K) : Prop where
  sub : M ⊆ E
  ne : ∀ j ∈ M, j ≠ 0
  one : (1 : K) ∈ M
  mul : ∀ a ∈ M, ∀ b ∈ M, a * b ∈ M

def localization (E : Subalgebra vk.integer K) (M : Set K) (hM : IsMultiplicativeNonzeroSubset E M) : Subalgebra vk.integer K where
  carrier := {x | ∃ j ∈ M, j * x ∈ E}
  mul_mem' := by
    rintro x y ⟨a, ha, hax⟩ ⟨b, hb, hby⟩
    refine ⟨a * b, hM.mul a ha b hb, ?_⟩
    have : a * b * (x * y) = (a * x) * (b * y) := by ring
    rw [this]; exact E.mul_mem hax hby
  add_mem' := by
    rintro x y ⟨a, ha, hax⟩ ⟨b, hb, hby⟩
    refine ⟨a * b, hM.mul a ha b hb, ?_⟩
    have : a * b * (x + y) = b * (a * x) + a * (b * y) := by ring
    rw [this]; exact E.add_mem (E.mul_mem (hM.sub hb) hax) (E.mul_mem (hM.sub ha) hby)
  algebraMap_mem' := fun c => ⟨1, hM.one, by rw [one_mul]; exact E.algebraMap_mem c⟩

theorem le_localization {E : Subalgebra vk.integer K} {M : Set K} (hM : IsMultiplicativeNonzeroSubset E M) : E ≤ localization E M hM :=
  fun x hx => ⟨1, hM.one, by rw [one_mul]; exact hx⟩

theorem inv_mem_localization {E : Subalgebra vk.integer K} {M : Set K} (hM : IsMultiplicativeNonzeroSubset E M) {j : K} (hj : j ∈ M) :
    j⁻¹ ∈ localization E M hM :=
  ⟨j, hj, by rw [mul_inv_cancel₀ (hM.ne j hj)]; exact E.one_mem⟩

theorem exists_mul_mem_of_forall_mem_localization {E : Subalgebra vk.integer K} {M : Set K} (hM : IsMultiplicativeNonzeroSubset E M) {ι : Type*} (s : Finset ι)
    (c : ι → K) (hc : ∀ i ∈ s, c i ∈ localization E M hM) : ∃ J ∈ M, ∀ i ∈ s, J * c i ∈ E := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, hM.one, by simp⟩
  | insert a s ha ih =>
    obtain ⟨J, hJ, hJs⟩ := ih (fun i hi => hc i (Finset.mem_insert_of_mem hi))
    obtain ⟨j, hj, hja⟩ := hc a (Finset.mem_insert_self a s)
    refine ⟨J * j, hM.mul J hJ j hj, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [mul_assoc]; exact E.mul_mem (hM.sub hJ) hja
    · rw [mul_comm J j, mul_assoc]; exact E.mul_mem (hM.sub hj) (hJs i hi)

theorem isNormal_localization (hnv : ∀ {A B : Subalgebra vk.integer K} {z : K}, A ≤ B → IsIntegral A z → IsIntegral B z)
    {E D : Subalgebra vk.integer K} {M : Set K} (hM : IsMultiplicativeNonzeroSubset E M) (hED : E ≤ D) (hD : IsNormal D)
    (hDL : D ≤ localization E M hM) : IsNormal (localization E M hM) := by
  intro x hx
  obtain ⟨p, hpm, hp⟩ := hx
  obtain ⟨J, hJ, hJc⟩ := exists_mul_mem_of_forall_mem_localization hM (Finset.range (p.natDegree + 1)) (fun i => (p.coeff i : K))
    (fun i _ => (p.coeff i).2)
  have hJL : J ∈ localization E M hM := le_localization hM (hM.sub hJ)
  set q := p.scaleRoots ⟨J, hJL⟩ with hq
  have hqm : q.Monic := (Polynomial.monic_scaleRoots_iff _).2 hpm
  have hq0 : Polynomial.aeval (J * x) q = 0 := by
    have := Polynomial.scaleRoots_aeval_eq_zero (A := K) (r := (⟨J, hJL⟩ : localization E M hM)) hp
    simpa using this
  have hcoef : ∀ i, ((q.coeff i : localization E M hM) : K) ∈ E := by
    intro i
    rw [hq, Polynomial.coeff_scaleRoots]
    by_cases hi : i < p.natDegree
    · obtain ⟨m, hm⟩ : ∃ m, p.natDegree - i = m + 1 := ⟨p.natDegree - i - 1, by omega⟩
      rw [hm]
      show (p.coeff i : K) * J ^ (m + 1) ∈ E
      rw [pow_succ, ← mul_assoc, mul_comm (p.coeff i : K), mul_assoc, mul_comm _ J]
      exact E.mul_mem (E.pow_mem (hM.sub hJ) m) (hJc i (Finset.mem_range.2 (by omega)))
    · rcases eq_or_lt_of_le (not_lt.1 hi) with h | h
      · rw [← h, Nat.sub_self, pow_zero, mul_one, hpm.coeff_natDegree]; exact E.one_mem
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h, zero_mul]; exact E.zero_mem
  set qK := q.map (algebraMap (localization E M hM) K)
  have hlift : qK ∈ Polynomial.lifts (algebraMap E K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, hcoef i⟩, rfl⟩
  obtain ⟨qE, hqE, -, hqEm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift (hqm.map _)
  have hint : IsIntegral E (J * x) := by
    refine ⟨qE, hqEm, ?_⟩
    rw [← Polynomial.eval_map, hqE, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hq0
  have hJx : J * x ∈ D := hD _ (hnv hED hint)
  have e : x = J⁻¹ * (J * x) := by rw [← mul_assoc, inv_mul_cancel₀ (hM.ne J hJ), one_mul]
  rw [e]
  exact (localization E M hM).mul_mem (inv_mem_localization hM hJ) (hDL hJx)
end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsCenterOfGaussPointOnCube
