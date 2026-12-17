import Desingularization.FunctorialResolution.FormalTubes.HahnNorm.Basic
import Mathlib.Algebra.Polynomial.Roots
universe u

namespace Desingularization.FunctorialResolution.TorusInvariantDescent

open Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.FormalTubes.HahnNorm Polynomial

variable {κ : Type u} [Field κ]

noncomputable def residueMap : HahnRing κ →+* κ where
  toFun := residue
  map_one' := residue_one
  map_mul' := residue_mul
  map_zero' := by simp [residue]
  map_add' := residue_add

theorem residueMap_zpow (u : (HahnRing κ)ˣ) (α : κ) (hα : α ≠ 0) (hu : (u : HahnRing κ) = HahnSeries.single 0 α) (n : ℤ) :
    residueMap ((u ^ n : (HahnRing κ)ˣ) : HahnRing κ) = α ^ n := by
  have key : ∀ v : (HahnRing κ)ˣ, residueMap (v : HahnRing κ) =
      ((Units.map (residueMap : HahnRing κ →+* κ).toMonoidHom v : κˣ) : κ) := fun v => rfl
  rw [key, map_zpow, Units.val_zpow_eq_zpow_val, ← key, hu]
  congr 1
  show (HahnSeries.single (0 : NNReal) α).coeff 0 = α
  simp

theorem exists_nonvanishing_laurent_value [Infinite κ] {ι : Type*} (s : Finset ι) (r : ι → κ) (n : ι → ℤ) (hn : Set.InjOn n s)
    (i₀ : ι) (hi₀ : i₀ ∈ s) (hr : r i₀ ≠ 0) : ∃ α : κ, α ≠ 0 ∧ ∑ i ∈ s, r i * α ^ n i ≠ 0 := by
  classical
  set m : ℤ := s.inf' ⟨i₀, hi₀⟩ n with hm
  have hmle : ∀ i ∈ s, m ≤ n i := fun i hi => Finset.inf'_le _ hi
  have hN : ∀ i ∈ s, (((n i - m).toNat : ℕ) : ℤ) = n i - m :=
    fun i hi => Int.toNat_of_nonneg (sub_nonneg.mpr (hmle i hi))
  set P : κ[X] := ∑ i ∈ s, C (r i) * X ^ (n i - m).toNat with hPdef
  have hP : P.coeff (n i₀ - m).toNat = r i₀ := by
    rw [hPdef, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro j hj hji
      rw [if_neg]
      intro h
      apply hji
      apply hn hj hi₀
      have h1 := hN j hj
      have h2 := hN i₀ hi₀
      omega
    · intro h
      exact absurd hi₀ h
  have hP0 : P ≠ 0 := by
    intro h
    apply hr
    rw [← hP, h, Polynomial.coeff_zero]
  obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset (insert 0 P.roots.toFinset)
  rw [Finset.mem_insert, not_or, Multiset.mem_toFinset, Polynomial.mem_roots hP0] at hα
  refine ⟨α, hα.1, ?_⟩
  have hsum : ∑ i ∈ s, r i * α ^ n i = α ^ m * P.eval α := by
    rw [hPdef, Polynomial.eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hni : n i = m + (((n i - m).toNat : ℕ) : ℤ) := by rw [hN i hi]; ring
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    conv_lhs => rw [hni, zpow_add₀ hα.1, zpow_natCast]
    ring
  rw [hsum]
  exact mul_ne_zero (zpow_ne_zero _ hα.1) hα.2

private lemma val_zpow_units_map_C (α : κ) (hα : α ≠ 0) (k : ℤ) :
    (((Units.map (HahnSeries.C : κ →+* HahnRing κ).toMonoidHom (Units.mk0 α hα)) ^ k : (HahnRing κ)ˣ) :
      HahnRing κ) = HahnSeries.C (α ^ k) := by
  rw [← map_zpow, Units.coe_map, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  rfl

theorem gauss_norm_bound_one_variable [Infinite κ] {ι : Type*} (s : Finset ι) (F : ι → HahnRing κ) (n : ι → ℤ) (hinj : Set.InjOn n s) (B : ℝ)
    (hB : ∀ u : (HahnRing κ)ˣ, hahnNorm (∑ i ∈ s, F i * ((u ^ n i : (HahnRing κ)ˣ) : HahnRing κ)) ≤ B) : ∀ i ∈ s, hahnNorm (F i) ≤ B := by
  classical
  intro i hi
  have hB0 : 0 ≤ B := le_trans (hahnNorm_nonneg _) (hB 1)
  by_cases hFi : F i = 0
  · rw [hFi, hahnNorm_zero]
    exact hB0
  set γ := (F i).order with hγ
  have hri : (F i).coeff γ ≠ 0 := fun h => hFi (HahnSeries.coeff_order_eq_zero.mp h)
  obtain ⟨α, hα, hsum⟩ := exists_nonvanishing_laurent_value s (fun j => (F j).coeff γ) n hinj i hi hri
  obtain ⟨u, hu⟩ : ∃ u : (HahnRing κ)ˣ, ∀ k : ℤ,
      ((u ^ k : (HahnRing κ)ˣ) : HahnRing κ) = HahnSeries.C (α ^ k) :=
    ⟨_, val_zpow_units_map_C α hα⟩
  have hcoeff : (∑ j ∈ s, F j * ((u ^ n j : (HahnRing κ)ˣ) : HahnRing κ)).coeff γ =
      ∑ j ∈ s, (F j).coeff γ * α ^ n j := by
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hu, mul_comm (F j), HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, mul_comm]
  have hS : (∑ j ∈ s, F j * ((u ^ n j : (HahnRing κ)ˣ) : HahnRing κ)).coeff γ ≠ 0 := by
    rw [hcoeff]
    exact hsum
  have hS0 := HahnSeries.ne_zero_of_coeff_ne_zero hS
  have hle := HahnSeries.order_le_of_coeff_ne_zero hS
  exact le_trans ((hahnNorm_le_hahnNorm_iff hFi hS0).mpr hle) (hB u)

theorem gauss_norm_bound_two_variables [Infinite κ] (s : Finset (ℤ × ℤ)) (F : ℤ × ℤ → HahnRing κ) (B : ℝ)
    (hB : ∀ a b : (HahnRing κ)ˣ, hahnNorm (∑ g ∈ s, F g * ((a ^ g.1 : (HahnRing κ)ˣ) : HahnRing κ) * ((b ^ g.2 : (HahnRing κ)ˣ) : HahnRing κ)) ≤ B) :
    ∀ g ∈ s, hahnNorm (F g) ≤ B := by
  classical
  set K : ℤ := ∑ g ∈ s, |g.1| with hK
  have hKle : ∀ g ∈ s, |g.1| ≤ K := fun g hg =>
    Finset.single_le_sum (f := fun g : ℤ × ℤ => |g.1|) (fun _ _ => abs_nonneg _) hg
  set L : ℤ := 2 * K + 1 with hL
  have hinj : Set.InjOn (fun g : ℤ × ℤ => g.1 + L * g.2) s := by
    intro g hg h hh hgh
    simp only at hgh
    have h1 := hKle g hg
    have h2 := hKle h hh
    rw [abs_le] at h1 h2
    have hL0 : 0 ≤ L := by omega
    have h22 : g.2 = h.2 := by
      rcases lt_trichotomy g.2 h.2 with hlt | heq | hgt
      · have := mul_le_mul_of_nonneg_left (show g.2 + 1 ≤ h.2 by omega) hL0
        nlinarith
      · exact heq
      · have := mul_le_mul_of_nonneg_left (show h.2 + 1 ≤ g.2 by omega) hL0
        nlinarith
    have h11 : g.1 = h.1 := by
      rw [h22] at hgh
      linarith
    exact Prod.ext h11 h22
  refine gauss_norm_bound_one_variable s F (fun g => g.1 + L * g.2) hinj B fun u => ?_
  calc hahnNorm (∑ g ∈ s, F g * ((u ^ (g.1 + L * g.2) : (HahnRing κ)ˣ) : HahnRing κ))
      = hahnNorm (∑ g ∈ s, F g * ((u ^ g.1 : (HahnRing κ)ˣ) : HahnRing κ) *
          (((u ^ L) ^ g.2 : (HahnRing κ)ˣ) : HahnRing κ)) := by
        congr 1
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [zpow_add, zpow_mul, Units.val_mul, mul_assoc]
    _ ≤ B := hB u (u ^ L)

end Desingularization.FunctorialResolution.TorusInvariantDescent
