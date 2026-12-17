import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussExtensionInvariance
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

section
variable {ι : Type} [DecidableEq ι]

def IsMonicBoundedBy (k : Type u) [Field k] {K' : Type u} [Field K'] [Algebra k K'] (F : MvPowerSeries ι K') (e : ι →₀ ℕ) : Prop :=
  (∀ m, coeff m F ≠ 0 → m ≤ e) ∧ coeff e F = 1 ∧ ∀ m, coeff m F ∈ (⊥ : Subalgebra k K')

theorem isMonicBoundedBy_one : IsMonicBoundedBy k (1 : MvPowerSeries ι K') 0 := by
  refine ⟨fun m h => ?_, by rw [coeff_one, if_pos rfl], fun m => ?_⟩
  · rw [coeff_one] at h
    split_ifs at h with h0
    · rw [h0]
    · exact absurd rfl h
  · rw [coeff_one]
    split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _

theorem isMonicBoundedBy_mul {F G : MvPowerSeries ι K'} {e e' : ι →₀ ℕ} (hF : IsMonicBoundedBy k F e) (hG : IsMonicBoundedBy k G e') :
    IsMonicBoundedBy k (F * G) (e + e') := by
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
    · intro h
      exfalso
      apply h
      simp
  · rw [coeff_mul]
    exact Subalgebra.sum_mem _ fun p _ => Subalgebra.mul_mem _ (hF.2.2 _) (hG.2.2 _)

theorem isMonicBoundedBy_one_add_X (a : ι) : IsMonicBoundedBy k (1 + X a : MvPowerSeries ι K') (Finsupp.single a 1) := by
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

theorem isMonicBoundedBy_pow {F : MvPowerSeries ι K'} {e : ι →₀ ℕ} (hF : IsMonicBoundedBy k F e) (n : ℕ) : IsMonicBoundedBy k (F ^ n) (n • e) := by
  induction n with
  | zero => rw [pow_zero, zero_smul]; exact isMonicBoundedBy_one
  | succ n ih => rw [pow_succ, succ_nsmul]; exact isMonicBoundedBy_mul ih hF

theorem isMonicBoundedBy_prod {α : Type} (s : Finset α) (F : α → MvPowerSeries ι K') (e : α → ι →₀ ℕ)
    (h : ∀ a ∈ s, IsMonicBoundedBy k (F a) (e a)) : IsMonicBoundedBy k (∏ a ∈ s, F a) (∑ a ∈ s, e a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact isMonicBoundedBy_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact isMonicBoundedBy_mul (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

noncomputable def onePlusXPow (K' : Type u) [Field K'] (d : ι →₀ ℕ) : MvPowerSeries ι K' :=
  ∏ a ∈ d.support, (1 + X a) ^ d a

theorem isMonicBoundedBy_onePlusXPow (d : ι →₀ ℕ) : IsMonicBoundedBy k (onePlusXPow K' d) d := by
  have key := isMonicBoundedBy_prod (k := k) d.support (fun a => (1 + X a : MvPowerSeries ι K') ^ d a)
    (fun a => d a • Finsupp.single a 1) (fun a _ => isMonicBoundedBy_pow (isMonicBoundedBy_one_add_X (k := k) a) _)
  have e : ∑ a ∈ d.support, d a • Finsupp.single a 1 = d := by
    conv_rhs => rw [← Finsupp.sum_single d]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [e] at key
  exact key

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionProperties
