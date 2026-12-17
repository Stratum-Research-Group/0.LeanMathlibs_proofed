import Desingularization.SemistableReduction.SncBlowups.CommonDenominators
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsPreparedChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem eq_zero_iff_sumFinsuppEquivProdFinsupp {σ σ' : Type} (d : (σ ⊕ σ') →₀ ℕ) :
    d = 0 ↔ (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0 ∧ (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 := by
  constructor
  · rintro rfl
    constructor <;> ext <;> simp
  · rintro ⟨h1, h2⟩
    ext (i | i)
    · simpa using DFunLike.congr_fun h1 i
    · simpa using DFunLike.congr_fun h2 i

theorem composeList_expand_eq_C (l : List (LocalPresentation k K)) (f : K) (h : ∀ p ∈ l, p.τ f = C f) : (composeList l).τ f = C f := by
  classical
  induction l with
  | nil => rfl
  | cons p l ih =>
    have h1 : (composeList l).τ f = C f := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have h2 : p.τ f = C f := h p List.mem_cons_self
    show compExpand p.τ (composeList l).τ f = C f
    ext d
    show coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1
      (p.τ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 ((composeList l).τ f))) = _
    rw [h1, coeff_C, coeff_C]
    by_cases hd2 : (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0
    · rw [if_pos hd2, h2, coeff_C]
      by_cases hd1 : (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0
      · rw [if_pos hd1, if_pos ((eq_zero_iff_sumFinsuppEquivProdFinsupp d).2 ⟨hd1, hd2⟩)]
      · rw [if_neg hd1, if_neg fun h => hd1 ((eq_zero_iff_sumFinsuppEquivProdFinsupp d).1 h).1]
    · rw [if_neg hd2, map_zero, map_zero, if_neg fun h => hd2 ((eq_zero_iff_sumFinsuppEquivProdFinsupp d).1 h).2]

theorem exists_pos_bound_forall_mem_list {α : Type*} (L : List α) (Z : α → ℝ → Prop)
    (h : ∀ p ∈ L, ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ m', 0 < m' → m' ≤ m₀ → Z p m') :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ m', 0 < m' → m' ≤ m₀ → ∀ p ∈ L, Z p m' := by
  induction L with
  | nil => exact ⟨1, one_pos, fun _ _ _ p hp => absurd hp List.not_mem_nil⟩
  | cons a L ih =>
    obtain ⟨m1, hm1, h1⟩ := h a List.mem_cons_self
    obtain ⟨m2, hm2, h2⟩ := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    refine ⟨min m1 m2, lt_min hm1 hm2, fun m' hm' hle p hp => ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h1 m' hm' (hle.trans (min_le_left _ _))
    · exact h2 m' hm' (hle.trans (min_le_right _ _)) p hp

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) (hb : Desingularization.LogRegularModels.IsUnitIn R b) : Desingularization.LogRegularModels.IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isMonomial_mul {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η) {f g : K} (hf : C.IsMonomial f) (hg : C.IsMonomial g) : C.IsMonomial (f * g) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b, ?_⟩
  have hx : ∏ i, C.x i ^ (a + b) i = (∏ i, C.x i ^ a i) * ∏ i, C.x i ^ b i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Pi.add_apply, zpow_add₀ (C.x_ne i)]
  rw [hx, ← div_mul_div_comm]
  exact isUnitIn_mul ha hb

theorem isMonomial_one {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η) : C.IsMonomial 1 :=
  ⟨0, by simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, div_one]
         exact ⟨C.R.one_mem, one_ne_zero, by rw [inv_one]; exact C.R.one_mem⟩⟩

theorem isMonomial_pow {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η) {f : K} (hf : C.IsMonomial f) (n : ℕ) : C.IsMonomial (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isMonomial_one C
  | succ n ih => rw [pow_succ]; exact isMonomial_mul C ih hf

theorem ne_zero_of_isMonomial {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η) {f : K} (hf : C.IsMonomial f) : f ≠ 0 := by
  rintro rfl
  obtain ⟨a, ha⟩ := hf
  exact ha.2.1 (by simp)

end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsPreparedChart
