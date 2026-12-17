import Desingularization.WeakFactorization.BirationalCobordism.LocalChartGenerators
import Desingularization.WeakFactorization.BirationalCobordism.ChartsHaveHomogeneousUnit
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.BirationalCobordism
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BallFamilies

universe u

variable {k : Type u} [Field k]

section
variable {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem mem_normalize_iff {A : Subalgebra k L} {x : L} : x ∈ Desingularization.LogRegularModels.normalization A ↔ IsIntegral A x := by
  unfold Desingularization.LogRegularModels.normalization
  constructor
  · intro hx
    have hle : Algebra.adjoin k {y : L | IsIntegral A y} ≤ (integralClosure A L).restrictScalars k :=
      Algebra.adjoin_le fun y hy => by
        rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
        exact hy
    have h2 := hle hx
    rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff] at h2
    exact h2
  · intro hx
    exact Algebra.subset_adjoin hx

theorem mul_mem_degree (F : GradedExtension k K L) {x y : L} {a b : ℤ} (hx : x ∈ F.homogeneousPart a) (hy : y ∈ F.homogeneousPart b) :
    x * y ∈ F.homogeneousPart (a + b) := by
  unfold GradedExtension.homogeneousPart at *
  exact F.grading.3 _ _ x y hx hy

theorem pow_mem_degree (F : GradedExtension k K L) {x : L} {a : ℤ} (hx : x ∈ F.homogeneousPart a) (j : ℕ) : x ^ j ∈ F.homogeneousPart (j * a) := by
  induction j with
  | zero =>
    unfold GradedExtension.homogeneousPart
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact F.grading.2
  | succ j ih =>
    rw [pow_succ]
    have h := mul_mem_degree F ih hx
    convert h using 2
    push_cast
    ring

theorem homogeneous_component_sum_eq_zero (G : _root_.Desingularization.LogRegularModels.TorusGrading k L 1) {ι : Type*} (t : Finset ι) (y : ι → L) (δ : ι → (Fin 1 → ℤ))
    (hy : ∀ j ∈ t, y j ∈ G.pc (δ j)) (δ0 : Fin 1 → ℤ) {x0 : L} (hx0 : x0 ∈ G.pc δ0)
    (hsum : x0 + ∑ j ∈ t, y j = 0) : x0 + ∑ j ∈ t.filter (fun j => δ j = δ0), y j = 0 := by
  have hind := G.5 δ0
  have hs0mem : x0 + ∑ j ∈ t.filter (fun j => δ j = δ0), y j ∈ G.pc δ0 :=
    Submodule.add_mem _ hx0 (Submodule.sum_mem _ fun j hj => by
      obtain ⟨hjt, hjd⟩ := Finset.mem_filter.mp hj
      rw [← hjd]
      exact hy j hjt)
  have hr : ∑ j ∈ t.filter (fun j => ¬ δ j = δ0), y j ∈ ⨆ l, ⨆ (_ : l ≠ δ0), G.pc l :=
    Submodule.sum_mem _ fun j hj => by
      obtain ⟨hjt, hjd⟩ := Finset.mem_filter.mp hj
      exact (le_iSup₂ (f := fun l (_ : l ≠ δ0) => G.pc l) (δ j) hjd) (hy j hjt)
  have hsplit := Finset.sum_filter_add_sum_filter_not t (fun j => δ j = δ0) y
  rw [← hsplit, ← add_assoc] at hsum
  have hneg := eq_neg_of_add_eq_zero_left hsum
  have hmem : x0 + ∑ j ∈ t.filter (fun j => δ j = δ0), y j ∈ ⨆ l, ⨆ (_ : l ≠ δ0), G.pc l := by
    rw [hneg]
    exact Submodule.neg_mem _ hr
  exact (Submodule.disjoint_def.mp hind) _ hs0mem hmem

theorem eq_const_of_apply_zero_eq {l : Fin 1 → ℤ} {c : ℤ} (h : l 0 = c) : l = fun _ => c := by
  funext i
  rw [Subsingleton.elim i 0]
  exact h

private theorem isUnitIn_mul_aux {R : Subalgebra k L} {x y : L}
    (hx : _root_.Desingularization.LogRegularModels.IsUnitIn R x) (hy : _root_.Desingularization.LogRegularModels.IsUnitIn R y) : _root_.Desingularization.LogRegularModels.IsUnitIn R (x * y) := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at *
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  refine ⟨R.mul_mem hx1 hy1, mul_ne_zero hx2 hy2, ?_⟩
  rw [mul_inv]
  exact R.mul_mem hx3 hy3

private theorem isUnitIn_pow_aux {R : Subalgebra k L} {x : L} (hx : _root_.Desingularization.LogRegularModels.IsUnitIn R x) (j : ℕ) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R (x ^ j) := by
  induction j with
  | zero =>
    unfold _root_.Desingularization.LogRegularModels.IsUnitIn
    simp only [pow_zero, inv_one]
    exact ⟨R.one_mem, one_ne_zero, R.one_mem⟩
  | succ j ih =>
    rw [pow_succ]
    exact isUnitIn_mul_aux ih hx

private theorem isUnitIn_inv_aux {R : Subalgebra k L} {x : L} (hx : _root_.Desingularization.LogRegularModels.IsUnitIn R x) : _root_.Desingularization.LogRegularModels.IsUnitIn R x⁻¹ := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at *
  obtain ⟨hx1, hx2, hx3⟩ := hx
  exact ⟨hx3, inv_ne_zero hx2, by rw [inv_inv]; exact hx1⟩

private theorem isUnitIn_neg_aux {R : Subalgebra k L} {x : L} (hx : _root_.Desingularization.LogRegularModels.IsUnitIn R x) : _root_.Desingularization.LogRegularModels.IsUnitIn R (-x) := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at *
  obtain ⟨hx1, hx2, hx3⟩ := hx
  exact ⟨R.neg_mem hx1, neg_ne_zero.mpr hx2, by rw [inv_neg]; exact R.neg_mem hx3⟩

private theorem exists_isUnitIn_of_sum_eq_one_aux {R : Subalgebra k L}
    (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) :
    ∀ (g : ι → L), ∑ i ∈ s, g i = 1 → (∀ i, g i ∈ R) → ∃ i ∈ s, _root_.Desingularization.LogRegularModels.IsUnitIn R (g i) := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra at hR
  induction s using Finset.induction_on with
  | empty =>
    intro g h _
    simp at h
  | @insert a s ha ih =>
    intro g hsum hg
    rw [Finset.sum_insert ha] at hsum
    rcases hR (g a) (hg a) with hu | hu
    · exact ⟨a, Finset.mem_insert_self a s, hu⟩
    · have heq : 1 - g a = ∑ i ∈ s, g i := by rw [← hsum]; ring
      rw [heq] at hu
      have hu' := hu
      unfold _root_.Desingularization.LogRegularModels.IsUnitIn at hu'
      obtain ⟨_, hu2, hu3⟩ := hu'
      obtain ⟨i, hi, hiu⟩ := ih (fun i => g i * (∑ i ∈ s, g i)⁻¹)
        (by rw [← Finset.sum_mul]; exact mul_inv_cancel₀ hu2)
        (fun i => R.mul_mem (hg i) hu3)
      refine ⟨i, Finset.mem_insert_of_mem hi, ?_⟩
      have hgi : g i = (g i * (∑ i ∈ s, g i)⁻¹) * ∑ i ∈ s, g i := by
        rw [mul_assoc, inv_mul_cancel₀ hu2, mul_one]
      rw [hgi]
      exact isUnitIn_mul_aux hiu hu

theorem exists_homogeneous_unit_of_integral (F : GradedExtension k K L) {C : Subalgebra k L} (hC : F.grading.IsInvariant C) {R : Subalgebra k L}
    (hRl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) (hCR : C ≤ R) {f : L} (hf : IsIntegral C f) (hfu : _root_.Desingularization.LogRegularModels.IsUnitIn R f) {m : ℤ}
    (hfm : f ∈ F.homogeneousPart m) : ∃ x ∈ C, _root_.Desingularization.LogRegularModels.IsUnitIn R x ∧ ∃ j : ℕ, 0 < j ∧ x ∈ F.homogeneousPart (j * m) := by
  unfold _root_.Desingularization.LogRegularModels.TorusGrading.IsInvariant at hC
  have hfu' := hfu
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at hfu'
  obtain ⟨hfR, hf0, hfiR⟩ := hfu'
  obtain ⟨p, hpm, hp⟩ := hf
  have hsum0 : f ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree, (p.coeff i : L) * f ^ i = 0 := by
    have h := hp
    rw [hpm.as_sum] at h
    simpa [Polynomial.eval₂_finsetSum] using h
  have hdec : ∀ i : ℕ, ∃ g : (Fin 1 → ℤ) →₀ L,
      (∀ l, g l ∈ F.grading.pc l ⊓ Subalgebra.toSubmodule C) ∧ (g.sum fun _ x => x) = (p.coeff i : L) :=
    fun i => (Submodule.mem_iSup_iff_exists_finsupp _ _).mp (hC (p.coeff i).2)
  choose g hg hgsum using hdec
  have hgC : ∀ x : (Σ _ : ℕ, Fin 1 → ℤ), g x.1 x.2 ∈ C := fun x =>
    (Submodule.mem_inf.mp (hg x.1 x.2)).2
  have hsum1 : f ^ p.natDegree + ∑ x ∈ (Finset.range p.natDegree).sigma (fun i => (g i).support),
      g x.1 x.2 * f ^ x.1 = 0 := by
    have hrw : ∀ i, (p.coeff i : L) * f ^ i = ∑ l ∈ (g i).support, g i l * f ^ i := by
      intro i
      rw [← hgsum i, Finsupp.sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun i _ => hrw i), Finset.sum_sigma'] at hsum0
    exact hsum0
  have hy : ∀ x ∈ (Finset.range p.natDegree).sigma (fun i => (g i).support),
      g x.1 x.2 * f ^ x.1 ∈ F.grading.pc (x.2 + fun _ => (x.1 : ℤ) * m) := by
    intro x _
    have h1 := (Submodule.mem_inf.mp (hg x.1 x.2)).1
    have h2 := pow_mem_degree F hfm x.1
    unfold GradedExtension.homogeneousPart at h2
    exact F.grading.3 _ _ _ _ h1 h2
  have hx0 : f ^ p.natDegree ∈ F.grading.pc (fun _ => (p.natDegree : ℤ) * m) := by
    have h2 := pow_mem_degree F hfm p.natDegree
    unfold GradedExtension.homogeneousPart at h2
    exact h2
  have hfilt := homogeneous_component_sum_eq_zero F.grading _ (fun x : (Σ _ : ℕ, Fin 1 → ℤ) => g x.1 x.2 * f ^ x.1)
    (fun x : (Σ _ : ℕ, Fin 1 → ℤ) => x.2 + fun _ => (x.1 : ℤ) * m) hy _ hx0 hsum1
  have hfn : f ^ p.natDegree * f⁻¹ ^ p.natDegree = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hf0, one_pow]
  have hone := congrArg (· * f⁻¹ ^ p.natDegree) hfilt
  simp only [add_mul, Finset.sum_mul, zero_mul, hfn] at hone
  have hone2 := eq_neg_of_add_eq_zero_left hone
  rw [← Finset.sum_neg_distrib] at hone2
  obtain ⟨x, hxS, hxu⟩ := exists_isUnitIn_of_sum_eq_one_aux hRl _ _ hone2.symm
    (fun x => by exact R.neg_mem (R.mul_mem (R.mul_mem (hCR (hgC x)) (R.pow_mem hfR _)) (R.pow_mem hfiR _)))
  obtain ⟨hxT, hδ⟩ := Finset.mem_filter.mp hxS
  have hlt : x.1 < p.natDegree := Finset.mem_range.mp (Finset.mem_sigma.mp hxT).1
  have h0 := congrFun hδ 0
  simp only [Pi.add_apply] at h0
  have hx2 : x.2 = fun _ => ((p.natDegree - x.1 : ℕ) : ℤ) * m :=
    eq_const_of_apply_zero_eq (by push_cast [Nat.cast_sub hlt.le]; linear_combination h0)
  have e1 : f ^ x.1 * f⁻¹ ^ x.1 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hf0, one_pow]
  have hgeq : g x.1 x.2 = -(-(g x.1 x.2 * f ^ x.1 * f⁻¹ ^ p.natDegree)) * f ^ p.natDegree * f⁻¹ ^ x.1 := by
    linear_combination (-(g x.1 x.2) * (f ^ p.natDegree * f⁻¹ ^ p.natDegree)) * e1 + (-(g x.1 x.2)) * hfn
  refine ⟨g x.1 x.2, hgC x, ?_, p.natDegree - x.1, Nat.sub_pos_of_lt hlt, ?_⟩
  · rw [hgeq]
    exact isUnitIn_mul_aux (isUnitIn_mul_aux (isUnitIn_neg_aux hxu) (isUnitIn_pow_aux hfu _))
      (isUnitIn_pow_aux (isUnitIn_inv_aux hfu) _)
  · unfold GradedExtension.homogeneousPart
    rw [← hx2]
    exact (Submodule.mem_inf.mp (hg x.1 x.2)).1

end

end Desingularization.WeakFactorization.BirationalCobordism
