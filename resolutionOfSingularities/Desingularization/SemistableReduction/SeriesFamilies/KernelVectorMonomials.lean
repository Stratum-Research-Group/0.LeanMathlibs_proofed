import Desingularization.SemistableReduction.SeriesFamilies.SubalgebraMapRename
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.RatioIndependence
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u

theorem exists_kernel_vectors_sum_mul_injective (N r : ℕ) (v : Fin N → Fin r → ℤ) :
    ∃ kk : Fin (N - r) → Fin N → ℤ, (∀ j l, ∑ i, kk j i * v i l = 0) ∧
      Function.Injective (fun β : Fin (N - r) →₀ ℕ => fun i => ∑ j, (β j : ℤ) * kk j i) := by
  classical
  let T : (Fin N → ℚ) →ₗ[ℚ] (Fin r → ℚ) := Matrix.mulVecLin (Matrix.of fun l i => (v i l : ℚ))
  have hrk : N - r ≤ Module.finrank ℚ (LinearMap.ker T) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker T
    have h2 : Module.finrank ℚ (LinearMap.range T) ≤ r := by
      have := Submodule.finrank_le (LinearMap.range T)
      simpa using this
    simp only [Module.finrank_fin_fun] at h1
    omega
  set d := Module.finrank ℚ (LinearMap.ker T)
  let bK := Module.finBasis ℚ (LinearMap.ker T)
  let w : Fin (N - r) → Fin N → ℚ := fun j => (bK (Fin.castLE hrk j) : Fin N → ℚ)
  have hw : LinearIndependent ℚ w := by
    have h1 := bK.linearIndependent.comp (Fin.castLE hrk) (Fin.castLE_injective hrk)
    exact h1.map' (LinearMap.ker T).subtype (Submodule.ker_subtype _)
  have hwT : ∀ j, T (w j) = 0 := fun j => (bK (Fin.castLE hrk j)).2
  let dn : Fin (N - r) → ℕ := fun j => ∏ i, (w j i).den
  have hdn : ∀ j, (dn j : ℚ) ≠ 0 := fun j => by
    simp only [dn, Nat.cast_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (w j i).den_nz
  let kk : Fin (N - r) → Fin N → ℤ := fun j i => (w j i).num * ∏ i' ∈ Finset.univ.erase i, ((w j i').den : ℤ)
  have hkk : ∀ j i, ((kk j i : ℤ) : ℚ) = (dn j : ℚ) * w j i := by
    intro j i
    simp only [kk, dn, Int.cast_mul, Int.cast_prod, Int.cast_natCast, Nat.cast_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun i' => ((w j i').den : ℚ)) (Finset.mem_univ i)]
    have := Rat.mul_den_eq_num (w j i)
    rw [← this]
    ring
  refine ⟨kk, fun j l => ?_, fun β β' h => ?_⟩
  · have h0 := congrFun (hwT j) l
    have e : (T (w j)) l = ∑ i, (v i l : ℚ) * w j i := by
      simp [T, Matrix.mulVec, dotProduct]
    rw [e] at h0
    simp only [Pi.zero_apply] at h0
    have : ((∑ i, kk j i * v i l : ℤ) : ℚ) = 0 := by
      push_cast
      simp_rw [hkk]
      rw [← mul_zero (dn j : ℚ), ← h0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    exact_mod_cast this
  · have h' : ∀ i, ∑ j, ((β j : ℚ) - β' j) * dn j * w j i = 0 := by
      intro i
      have := congrFun h i
      simp only at this
      have hq : ((∑ j, (β j : ℤ) * kk j i : ℤ) : ℚ) = ((∑ j, (β' j : ℤ) * kk j i : ℤ) : ℚ) := by rw [this]
      push_cast at hq
      simp_rw [hkk] at hq
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hq
      rw [← hq]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hli := Fintype.linearIndependent_iff.mp hw (fun j => ((β j : ℚ) - β' j) * dn j) (by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact h' i)
    ext j
    have := hli j
    rcases mul_eq_zero.mp this with h1 | h1
    · exact_mod_cast sub_eq_zero.mp h1
    · exact absurd h1 (hdn j)

theorem zpow_finset_sum {G : Type*} [CommGroup G] (a : G) {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    a ^ (∑ j ∈ s, f j) = ∏ j ∈ s, a ^ f j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, zpow_add, ih]

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def unitsSubgroup (R : Subalgebra k K) : Subgroup Kˣ where
  carrier := {x | IsUnitIn R (x : K)}
  mul_mem' := by
    rintro a b ⟨ha1, ha2, ha3⟩ ⟨hb1, hb2, hb3⟩
    refine ⟨?_, ?_, ?_⟩
    · push_cast; exact R.mul_mem ha1 hb1
    · push_cast; exact mul_ne_zero ha2 hb2
    · push_cast; rw [mul_inv]; exact R.mul_mem ha3 hb3
  one_mem' := ⟨by simp [R.one_mem], by simp, by simp [R.one_mem]⟩
  inv_mem' := by
    rintro a ⟨ha1, ha2, ha3⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa using ha3
    · simp
    · simpa using ha1

theorem prod_pow_toNat_div_prod_eq_prod_div_zpow {L : Type*} [Field L] {N t : ℕ} {x y : Fin N → L} (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (kk : Fin t → Fin N → ℤ) (j : Fin t) :
    (∏ i, x i ^ (kk j i).toNat * y i ^ (-kk j i).toNat) / (∏ i, y i ^ (kk j i).toNat * x i ^ (-kk j i).toNat) =
      ∏ i, (x i / y i) ^ kk j i := by
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  conv_rhs => rw [← Int.toNat_sub_toNat_neg (kk j i)]
  rw [zpow_sub₀ (div_ne_zero (hx i) (hy i)), zpow_natCast, zpow_natCast, div_pow, div_pow]
  have := hx i; have := hy i
  field_simp

theorem isUnitIn_prod_div_zpow_of_sum_mul_sub_eq_zero (ξ : Subalgebra k K) {N r t : ℕ} (n n' : Fin N → K) (hn : ∀ i, n i ≠ 0) (hn' : ∀ i, n' i ≠ 0)
    (e : Fin r → Kˣ) (a a' : Fin N → Fin r → ℕ) (ha : ∀ i, Desingularization.LogRegularModels.IsUnitIn ξ (n i / ∏ l, (e l : K) ^ a i l))
    (ha' : ∀ i, Desingularization.LogRegularModels.IsUnitIn ξ (n' i / ∏ l, (e l : K) ^ a' i l)) (kk : Fin t → Fin N → ℤ)
    (hker : ∀ j l, ∑ i, kk j i * ((a i l : ℤ) - a' i l) = 0) (j : Fin t) :
    Desingularization.LogRegularModels.IsUnitIn ξ (∏ i, (n i / n' i) ^ kk j i) := by
  let nu : Fin N → Kˣ := fun i => Units.mk0 (n i) (hn i)
  let nu' : Fin N → Kˣ := fun i => Units.mk0 (n' i) (hn' i)
  let U : Fin N → Kˣ := fun i => nu i / ∏ l, e l ^ a i l
  let U' : Fin N → Kˣ := fun i => nu' i / ∏ l, e l ^ a' i l
  have hU : ∀ i, U i ∈ unitsSubgroup ξ := fun i => by
    show Desingularization.LogRegularModels.IsUnitIn ξ ((U i : Kˣ) : K); simpa [U, nu] using ha i
  have hU' : ∀ i, U' i ∈ unitsSubgroup ξ := fun i => by
    show Desingularization.LogRegularModels.IsUnitIn ξ ((U' i : Kˣ) : K); simpa [U', nu'] using ha' i
  have key : ∏ i, (nu i / nu' i) ^ kk j i = ∏ i, (U i / U' i) ^ kk j i := by
    have e1 : ∀ i, nu i / nu' i = U i / U' i * ∏ l, e l ^ ((a i l : ℤ) - a' i l) := by
      intro i
      have h2 : ∏ l, e l ^ ((a i l : ℤ) - a' i l) = (∏ l, e l ^ a i l) / ∏ l, e l ^ a' i l := by
        rw [← Finset.prod_div_distrib]
        exact Finset.prod_congr rfl fun l _ => by rw [zpow_sub, zpow_natCast, zpow_natCast, div_eq_mul_inv]
      rw [h2]
      simp only [U, U']
      rw [div_div_div_eq, div_mul_div_comm, div_eq_div_iff_mul_eq_mul]
      ac_rfl
    simp_rw [e1, mul_zpow, Finset.prod_mul_distrib]
    have e2 : ∏ i, (∏ l, e l ^ ((a i l : ℤ) - a' i l)) ^ kk j i = 1 := by
      simp_rw [← Finset.prod_zpow, ← zpow_mul]
      rw [Finset.prod_comm]
      refine Finset.prod_eq_one fun l _ => ?_
      rw [← zpow_finset_sum]
      have := hker j l
      rw [show ∑ i, ((a i l : ℤ) - a' i l) * kk j i = 0 by rw [← this]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _]
      exact zpow_zero _
    rw [e2, mul_one]
  have hmem : ∏ i, (U i / U' i) ^ kk j i ∈ unitsSubgroup ξ :=
    Subgroup.prod_mem _ fun i _ => Subgroup.zpow_mem _ (Subgroup.div_mem _ (hU i) (hU' i)) _
  have hval : (((∏ i, (nu i / nu' i) ^ kk j i : Kˣ)) : K) = ∏ i, (n i / n' i) ^ kk j i := by
    push_cast
    rfl
  rw [← hval, key]
  exact hmem

end
end Desingularization.SemistableReduction.BallFamilies.RatioIndependence
