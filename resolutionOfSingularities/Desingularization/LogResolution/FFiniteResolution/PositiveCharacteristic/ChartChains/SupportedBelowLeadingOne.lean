import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.CubeCoordinateDataConditions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.BallBoundProperties
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ScalingMoveFixesTorusSeminorm
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable (w : SeminormPoint k K)

theorem toFun_zero : w.v 0 = 0 := (w.supp 0 w.R.zero_mem).2 (fun h => h.2.1 rfl)

theorem toFun_neg_one : w.v (-1) = 1 := by
  have h1 := w.mul (-1) (w.R.neg_mem w.R.one_mem) (-1) (w.R.neg_mem w.R.one_mem)
  rw [neg_one_mul, neg_neg, w.one] at h1
  rcases mul_self_eq_one_iff.mp h1.symm with h | h
  · exact h
  · linarith [w.nonneg (-1)]

theorem toFun_neg {x : K} (hx : x ∈ w.R) : w.v (-x) = w.v x := by
  rw [← neg_one_mul, w.mul _ (w.R.neg_mem w.R.one_mem) _ hx, toFun_neg_one, one_mul]

theorem toFun_sub_le_max {x y : K} (hx : x ∈ w.R) (hy : y ∈ w.R) : w.v (x - y) ≤ max (w.v x) (w.v y) := by
  rw [sub_eq_add_neg]
  have := w.add x hx (-y) (w.R.neg_mem hy)
  rwa [toFun_neg w hy] at this

theorem sum_mem_support_and_toFun_sum_le {α : Type*} (s : Finset α) (f : α → K) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ j ∈ s, f j ∈ w.R ∧ w.v (f j) ≤ t) : (∑ j ∈ s, f j) ∈ w.R ∧ w.v (∑ j ∈ s, f j) ≤ t := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact ⟨w.R.zero_mem, by rw [toFun_zero]; exact ht⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    exact ⟨w.R.add_mem h1.1 h2.1, (w.add _ h1.1 _ h2.1).trans (max_le h1.2 h2.2)⟩

theorem mem_support_and_toFun_le_one_of_mem_bot {x : K} (hx : x ∈ (⊥ : Subalgebra k K)) : x ∈ w.R ∧ w.v x ≤ 1 := by
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hx
  exact ⟨w.R.algebraMap_mem c, w.triv c⟩

end

theorem radiusPow_one {σ : Type} (d : σ →₀ ℕ) : radiusPow (fun _ => (1 : ℝ)) d = 1 := by
  unfold radiusPow; simp [Finsupp.prod]

section
variable {ι : Type} [DecidableEq ι]

def IsSupportedBelowWithLeadingOne (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K] (F : MvPowerSeries ι K) (e : ι →₀ ℕ) : Prop :=
  (∀ m, coeff m F ≠ 0 → m ≤ e) ∧ coeff e F = 1 ∧ ∀ m, coeff m F ∈ (⊥ : Subalgebra k K)

theorem isSupportedBelowWithLeadingOne_one : IsSupportedBelowWithLeadingOne k (1 : MvPowerSeries ι K) 0 := by
  refine ⟨fun m h => ?_, by rw [coeff_one, if_pos rfl], fun m => ?_⟩
  · rw [coeff_one] at h
    split_ifs at h with h0
    · rw [h0]
    · exact absurd rfl h
  · rw [coeff_one]
    split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _

theorem isSupportedBelowWithLeadingOne_mul {F G : MvPowerSeries ι K} {e e' : ι →₀ ℕ} (hF : IsSupportedBelowWithLeadingOne k F e) (hG : IsSupportedBelowWithLeadingOne k G e') :
    IsSupportedBelowWithLeadingOne k (F * G) (e + e') := by
  refine ⟨fun m h => ?_, ?_, fun m => ?_⟩
  · rw [coeff_mul] at h
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [← hp]
    exact add_le_add (hF.1 _ (left_ne_zero_of_mul hne)) (hG.1 _ (right_ne_zero_of_mul hne))
  · rw [coeff_mul, Finset.sum_eq_single (e, e')]
    · rw [hF.2.1, hG.2.1, one_mul]
    · rintro ⟨a, b⟩ hp hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      by_contra h
      have ha := hF.1 a (left_ne_zero_of_mul h)
      have hb := hG.1 b (right_ne_zero_of_mul h)
      have hp' : a + b = e + e' := hp
      have h1 : e ≤ a := by
        have : e + e' ≤ a + e' := by rw [← hp']; exact add_le_add le_rfl hb
        exact le_of_add_le_add_right this
      have h2 : e' ≤ b := by
        have : e + e' ≤ e + b := by rw [← hp']; exact add_le_add ha le_rfl
        exact le_of_add_le_add_left this
      exact hne (Prod.ext (le_antisymm ha h1) (le_antisymm hb h2))
    · intro h; exfalso; apply h; simp
  · rw [coeff_mul]
    exact Subalgebra.sum_mem _ fun p _ => Subalgebra.mul_mem _ (hF.2.2 _) (hG.2.2 _)

theorem isSupportedBelowWithLeadingOne_one_add_X (a : ι) : IsSupportedBelowWithLeadingOne k (1 + X a : MvPowerSeries ι K) (Finsupp.single a 1) := by
  have hs : (Finsupp.single a 1 : ι →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  refine ⟨fun m h => ?_, ?_, fun m => ?_⟩
  · by_cases h1 : m = 0
    · rw [h1]; exact zero_le
    by_cases h2 : m = Finsupp.single a 1
    · rw [h2]
    rw [map_add, coeff_one, coeff_X, if_neg h1, if_neg h2, add_zero] at h
    exact absurd rfl h
  · rw [map_add, coeff_one, coeff_X, if_neg hs, if_pos rfl, zero_add]
  · rw [map_add, coeff_one, coeff_X]
    exact Subalgebra.add_mem _ (by split_ifs <;> simp) (by split_ifs <;> simp)

theorem isSupportedBelowWithLeadingOne_pow {F : MvPowerSeries ι K} {e : ι →₀ ℕ} (hF : IsSupportedBelowWithLeadingOne k F e) (n : ℕ) : IsSupportedBelowWithLeadingOne k (F ^ n) (n • e) := by
  induction n with
  | zero => rw [pow_zero, zero_smul]; exact isSupportedBelowWithLeadingOne_one
  | succ n ih => rw [pow_succ, succ_nsmul]; exact isSupportedBelowWithLeadingOne_mul ih hF

theorem isSupportedBelowWithLeadingOne_prod {α : Type} (s : Finset α) (F : α → MvPowerSeries ι K) (e : α → ι →₀ ℕ)
    (h : ∀ a ∈ s, IsSupportedBelowWithLeadingOne k (F a) (e a)) : IsSupportedBelowWithLeadingOne k (∏ a ∈ s, F a) (∑ a ∈ s, e a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact isSupportedBelowWithLeadingOne_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact isSupportedBelowWithLeadingOne_mul (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

variable [Fintype ι]

noncomputable def onePlusXPow (K : Type u) [Field K] (e : ι →₀ ℕ) : MvPowerSeries ι K :=
  ∏ a : ι, (1 + X a) ^ e a

theorem isSupportedBelowWithLeadingOne_onePlusXPow (e : ι →₀ ℕ) : IsSupportedBelowWithLeadingOne k (onePlusXPow K e) e := by
  have := isSupportedBelowWithLeadingOne_prod (k := k) Finset.univ (fun a => (1 + X a : MvPowerSeries ι K) ^ e a)
    (fun a => e a • Finsupp.single a 1) (fun a _ => isSupportedBelowWithLeadingOne_pow (isSupportedBelowWithLeadingOne_one_add_X (k := k) a) _)
  have h : ∑ a : ι, e a • Finsupp.single a 1 = e := by
    conv_rhs => rw [← Finsupp.univ_sum_single e]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [h] at this
  exact this

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ScalingMoveFixesTorusSeminorm
