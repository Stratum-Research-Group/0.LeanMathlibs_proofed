import Desingularization.WeakFactorization.WallCharts.FromData.TailSpans
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.WallCharts.FromData
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates Desingularization.WeakFactorization Desingularization.WeakFactorization.WallCharts
universe u

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sum_le_of_weight_bound (N : Finset ι) (w : ι → ℤ) (β : ι → ℕ) (W : ℕ) (l : ℤ)
    (hW : ∀ i, |w i| ≤ W) (hz : ∀ i ∈ N, 0 < β i → w i ≠ 0) (hl : ∑ i ∈ N, (β i : ℤ) * w i = l)
    (hsm : ∀ i ∈ N, 0 < w i → β i < W) :
    (∑ i ∈ N, (β i : ℤ)) ≤ N.card * W * (W + 1) + |l| := by
  have key : ∀ i ∈ N, (β i : ℤ) + (β i : ℤ) * w i ≤ (W : ℤ) * (W + 1) := by
    intro i hi
    have hb0 : (0 : ℤ) ≤ β i := Int.natCast_nonneg _
    have hW0 : (0 : ℤ) ≤ W := Int.natCast_nonneg _
    obtain ⟨hWl, hWu⟩ := abs_le.1 (hW i)
    rcases lt_trichotomy (w i) 0 with hneg | hzero | hpos
    · nlinarith [mul_nonneg hb0 (show (0 : ℤ) ≤ -w i - 1 by omega)]
    · have hβ : β i = 0 := by
        by_contra hne
        exact hz i hi (Nat.pos_of_ne_zero hne) hzero
      rw [hβ, hzero]
      push_cast
      nlinarith
    · have hlt : (β i : ℤ) + 1 ≤ W := by exact_mod_cast hsm i hi hpos
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ W - 1 - β i by omega) (show (0 : ℤ) ≤ w i + 1 by omega),
        mul_nonneg (show (0 : ℤ) ≤ W - 1 by omega) (show (0 : ℤ) ≤ W - w i by omega)]
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, hl, Finset.sum_const, nsmul_eq_mul] at hsum
  have habs := neg_abs_le l
  nlinarith

theorem exists_weight_zero_subsum (N : Finset ι) (w : ι → ℤ) (β : ι → ℕ) (W : ℕ) (l : ℤ)
    (hW : ∀ i, |w i| ≤ W) (hw0 : ∀ i ∉ N, w i = 0)
    (hB : N.card * W * (W + 1) + l.natAbs + 1 ≤ ∑ i ∈ N, β i) (hl : ∑ i, (β i : ℤ) * w i = l) :
    ∃ γ : ι → ℕ, (∀ i, γ i ≤ β i) ∧ (∃ i ∈ N, 0 < γ i) ∧ ∑ i, (γ i : ℤ) * w i = 0 := by
  classical
  have hlN : ∑ i ∈ N, (β i : ℤ) * w i = l :=
    (Finset.sum_subset (Finset.subset_univ N) (fun i _ hi => by rw [hw0 i hi, mul_zero])).trans hl
  have hB' : (N.card * W * (W + 1) : ℤ) + |l| + 1 ≤ ∑ i ∈ N, (β i : ℤ) := by
    have h := (Nat.cast_le (α := ℤ)).2 hB
    push_cast [Int.natCast_natAbs] at h
    exact h
  by_cases hz : ∀ i ∈ N, 0 < β i → w i ≠ 0
  · obtain ⟨p, hpN, hpw, hpβ⟩ : ∃ p ∈ N, 0 < w p ∧ W ≤ β p := by
      by_contra hcon
      push Not at hcon
      have := sum_le_of_weight_bound N w β W l hW hz hlN hcon
      linarith
    obtain ⟨q, hqN, hqw, hqβ⟩ : ∃ q ∈ N, 0 < -w q ∧ W ≤ β q := by
      by_contra hcon
      push Not at hcon
      have := sum_le_of_weight_bound N (fun i => -w i) β W (-l) (fun i => by rw [abs_neg]; exact hW i)
        (fun i hi hβ => neg_ne_zero.2 (hz i hi hβ))
        (by simp only [mul_neg, Finset.sum_neg_distrib, hlN]) hcon
      rw [abs_neg] at this
      linarith
    have hpq : p ≠ q := by
      rintro rfl
      linarith
    obtain ⟨hpl, hpu⟩ := abs_le.1 (hW p)
    obtain ⟨hql, hqu⟩ := abs_le.1 (hW q)
    refine ⟨fun j => (if j = p then (w q).natAbs else 0) + (if j = q then (w p).natAbs else 0),
      fun j => ?_, ⟨p, hpN, ?_⟩, ?_⟩
    · beta_reduce
      split_ifs with h1 h2 h2
      · exact absurd (h1.symm.trans h2) hpq
      · subst h1
        omega
      · subst h2
        omega
      · omega
    · beta_reduce
      rw [if_pos rfl, if_neg hpq]
      omega
    · simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_zero, add_mul, ite_mul, zero_mul,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Int.natCast_natAbs]
      rw [abs_of_neg (by linarith : w q < 0), abs_of_pos hpw]
      ring
  · push Not at hz
    obtain ⟨j0, hj0N, hj0β, hj0w⟩ := hz
    refine ⟨fun j => if j = j0 then 1 else 0, fun j => ?_, ⟨j0, hj0N, by simp⟩, ?_⟩
    · beta_reduce
      split_ifs with h1
      · subst h1
        omega
      · omega
    · simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, hj0w]

end

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

private lemma hasMuWeight_prod_pow_of_weights {ι : Type*} [DecidableEq ι] {i : K →ₐ[k] L} {μ : L}
    (hμ : μ ≠ 0) (s : Finset ι) (a : ι → L) (w : ι → ℤ) (n : ι → ℕ)
    (h : ∀ j, Desingularization.SemistableReduction.BallFamilies.HasMuWeight i μ (w j) (a j)) :
    Desingularization.SemistableReduction.BallFamilies.HasMuWeight i μ (∑ j ∈ s, (n j : ℤ) * w j)
      (∏ j ∈ s, a j ^ n j) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.hasMuWeight_one i (μ := μ)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    exact Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.hasMuWeight_mul i hμ
      (Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.hasMuWeight_pow i hμ (h j) (n j)) ih

private lemma isUnitIn_left_of_mul {R : Subalgebra k L} {u v : L} (hu : u ∈ R) (hv : v ∈ R)
    (h : Desingularization.LogRegularModels.IsUnitIn R (u * v)) :
    Desingularization.LogRegularModels.IsUnitIn R u := by
  rw [Desingularization.LogRegularModels.IsUnitIn.eq_1] at h ⊢
  obtain ⟨-, hne, hinv⟩ := h
  have hu0 : u ≠ 0 := left_ne_zero_of_mul hne
  have hv0 : v ≠ 0 := right_ne_zero_of_mul hne
  refine ⟨hu, hu0, ?_⟩
  have : u⁻¹ = v * (u * v)⁻¹ := by field_simp
  rw [this]
  exact R.mul_mem hv hinv

theorem prod_pow_mem_of_large_degree {ι : Type*} [Fintype ι] [DecidableEq ι] (hb : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {R : Subalgebra k L} (hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R)
    (i : K →ₐ[k] L) {μ : L} (ht : Transcendental i.fieldRange μ) (a : ι → L) (w : ι → ℤ) (N : Finset ι)
    (haR : ∀ j, a j ∈ R) (haw : ∀ j, Desingularization.SemistableReduction.BallFamilies.HasMuWeight i μ (w j) (a j)) (haN : ∀ j ∈ N, ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R (a j))
    (hw0 : ∀ j ∉ N, w j = 0) (W : ℕ) (hW : ∀ j, |w j| ≤ W) (δ : ι → ℕ) {l : ℤ}
    (hB : N.card * W * (W + 1) + l.natAbs + 1 ≤ ∑ j ∈ N, δ j) (hl : ∑ j, (δ j : ℤ) * w j = l) :
    ∏ j, a j ^ δ j ∈ Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.nonUnitsIdeal (i := i) hb hloc • Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightSubmodule i μ R l := by
  classical
  obtain ⟨γ, hγδ, ⟨j0, hj0N, hj0⟩, hγ0⟩ := exists_weight_zero_subsum N w δ W l hW hw0 hB hl
  have hμ : μ ≠ 0 := by
    rintro rfl
    exact ht isAlgebraic_zero
  have hxy : ∏ j, a j ^ δ j = (∏ j, a j ^ γ j) * ∏ j, a j ^ (δ j - γ j) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← pow_add, Nat.add_sub_cancel' (hγδ j)]
  have hxR : (∏ j, a j ^ γ j) ∈ R := Subalgebra.prod_mem R fun j _ => pow_mem (haR j) _
  have hyR : (∏ j, a j ^ (δ j - γ j)) ∈ R := Subalgebra.prod_mem R fun j _ => pow_mem (haR j) _
  have hxw := hasMuWeight_prod_pow_of_weights (i := i) hμ Finset.univ a w γ haw
  rw [hγ0] at hxw
  have hyw := hasMuWeight_prod_pow_of_weights (i := i) hμ Finset.univ a w (fun j => δ j - γ j) haw
  have hyl : ∑ j, ((δ j - γ j : ℕ) : ℤ) * w j = l := by
    have : ∑ j, ((δ j - γ j : ℕ) : ℤ) * w j = ∑ j, (δ j : ℤ) * w j - ∑ j, (γ j : ℤ) * w j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.cast_sub (hγδ j)]
      ring
    rw [this, hγ0, sub_zero, hl]
  rw [hyl] at hyw
  have hxZ : (∏ j, a j ^ γ j) ∈
      Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightZeroSubalgebra i R := by
    obtain ⟨g, hg⟩ := hxw
    rw [zpow_zero, mul_one] at hg
    show _ ∈ Subalgebra.map i (Subalgebra.comap i R)
    exact Subalgebra.mem_map.2 ⟨g, (Subalgebra.mem_comap _ _ _).2 (hg ▸ hxR), hg.symm⟩
  have hxU : ¬ Desingularization.LogRegularModels.IsUnitIn R (∏ j, a j ^ γ j) := by
    intro hu
    obtain ⟨m, hm⟩ : ∃ m, γ j0 = m + 1 := ⟨γ j0 - 1, by omega⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j0), hm, pow_succ', mul_assoc] at hu
    refine haN j0 hj0N (isUnitIn_left_of_mul (haR j0) ?_ hu)
    exact R.mul_mem (pow_mem (haR j0) _) (Subalgebra.prod_mem R fun j _ => pow_mem (haR j) _)
  have hxI : (⟨_, hxZ⟩ : Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightZeroSubalgebra i R) ∈
      Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.nonUnitsIdeal (i := i) hb hloc := by
    show (∏ j, a j ^ γ j) ∈ Desingularization.LogRegularModels.nonUnits R
    exact ⟨hxR, hxU⟩
  have hyV : (∏ j, a j ^ (δ j - γ j)) ∈
      Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightSubmodule i μ R l := by
    show _ ∈ R ∧ _
    exact ⟨hyR, hyw⟩
  have := Submodule.smul_mem_smul hxI hyV
  rw [hxy]
  simpa [Subalgebra.smul_def] using this

end Desingularization.WeakFactorization.WallCharts.FromData
