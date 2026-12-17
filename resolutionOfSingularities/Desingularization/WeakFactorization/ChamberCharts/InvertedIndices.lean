import Desingularization.WeakFactorization.ChamberCharts.OverPoint.LocalAlgebras
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.ChamberCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
variable {F : GradedExtension k K L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {Wd : Wall F Y I} {C : Chamber F}

section
variable (F) (Ch : ToricChart k K)

theorem gradedMonomial_zero : gradedMonomial F Ch 0 = 1 := by
  have h := gradedMonomial_add F Ch 0 0
  rw [add_zero] at h
  exact mul_left_cancel₀ (gradedMonomial_ne_zero F Ch 0) (h.symm.trans (mul_one _).symm)

theorem gradedMonomial_nsmul (m : Fin Ch.dim → ℤ) (c : ℕ) : gradedMonomial F Ch (c • m) = gradedMonomial F Ch m ^ c := by
  induction c with
  | zero => rw [zero_nsmul, gradedMonomial_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, gradedMonomial_add, ih, pow_succ]

private theorem gradedMonomial_zsmul_aux (m : Fin Ch.dim → ℤ) (z : ℤ) :
    gradedMonomial F Ch (z • m) = gradedMonomial F Ch m ^ z := by
  cases z with
  | ofNat n => rw [Int.ofNat_eq_natCast, natCast_zsmul, zpow_natCast, gradedMonomial_nsmul]
  | negSucc n => rw [negSucc_zsmul, gradedMonomial_neg, gradedMonomial_nsmul, zpow_negSucc]

theorem gradedMonomial_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin Ch.dim → ℤ)) :
    gradedMonomial F Ch (∑ i ∈ s, f i) = ∏ i ∈ s, gradedMonomial F Ch (f i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty, Finset.prod_empty, gradedMonomial_zero]
  · intro i s hi ih
    rw [Finset.sum_insert hi, Finset.prod_insert hi, gradedMonomial_add, ih]

end

section
variable {M : Type u} [Field M] [Algebra k M] {R : Subalgebra k M}

theorem isUnitIn_mul {x y : M} (hx : _root_.Desingularization.LogRegularModels.IsUnitIn R x) (hy : _root_.Desingularization.LogRegularModels.IsUnitIn R y) : _root_.Desingularization.LogRegularModels.IsUnitIn R (x * y) := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at *
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  refine ⟨mul_mem hx1 hy1, mul_ne_zero hx2 hy2, ?_⟩
  rw [mul_inv]
  exact mul_mem hx3 hy3

theorem isUnitIn_pow {x : M} (hx : _root_.Desingularization.LogRegularModels.IsUnitIn R x) (n : ℕ) : _root_.Desingularization.LogRegularModels.IsUnitIn R (x ^ n) := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at *
  obtain ⟨hx1, hx2, hx3⟩ := hx
  refine ⟨pow_mem hx1 n, pow_ne_zero n hx2, ?_⟩
  rw [← inv_pow]
  exact pow_mem hx3 n

theorem isUnitIn_inv {x : M} (hx : _root_.Desingularization.LogRegularModels.IsUnitIn R x) : _root_.Desingularization.LogRegularModels.IsUnitIn R x⁻¹ := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at *
  obtain ⟨hx1, hx2, hx3⟩ := hx
  refine ⟨hx3, inv_ne_zero hx2, ?_⟩
  rw [inv_inv]
  exact hx1

theorem isUnitIn_of_mul_left {x y : M} (hx : x ∈ R) (hy : y ∈ R) (h : _root_.Desingularization.LogRegularModels.IsUnitIn R (x * y)) : _root_.Desingularization.LogRegularModels.IsUnitIn R x := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at *
  obtain ⟨-, hxy, hinv⟩ := h
  have hy0 : y ≠ 0 := right_ne_zero_of_mul hxy
  refine ⟨hx, left_ne_zero_of_mul hxy, ?_⟩
  have e : x⁻¹ = y * (x * y)⁻¹ := by
    rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hy0, mul_one]
  rw [e]
  exact mul_mem hy hinv

private theorem isUnitIn_zpow_aux {x : M} (hx : _root_.Desingularization.LogRegularModels.IsUnitIn R x) (z : ℤ) : _root_.Desingularization.LogRegularModels.IsUnitIn R (x ^ z) := by
  cases z with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact isUnitIn_pow hx n
  | negSucc n =>
    rw [zpow_negSucc]
    exact isUnitIn_inv (isUnitIn_pow hx _)

theorem isUnitIn_prod {ι : Type*} (s : Finset ι) (f : ι → M) (h : ∀ i ∈ s, _root_.Desingularization.LogRegularModels.IsUnitIn R (f i)) : _root_.Desingularization.LogRegularModels.IsUnitIn R (∏ i ∈ s, f i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.prod_empty]
    unfold _root_.Desingularization.LogRegularModels.IsUnitIn
    refine ⟨one_mem _, one_ne_zero, ?_⟩
    rw [inv_one]
    exact one_mem _
  · intro i s hi ih h
    rw [Finset.prod_insert hi]
    exact isUnitIn_mul (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem add_mem_nonUnits_aux (hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) {a b : M}
    (ha : a ∈ _root_.Desingularization.LogRegularModels.nonUnits R) (hb : b ∈ _root_.Desingularization.LogRegularModels.nonUnits R) : a + b ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
  unfold _root_.Desingularization.LogRegularModels.nonUnits at *
  rw [Set.mem_ofPred_eq] at ha hb ⊢
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  refine ⟨add_mem ha1 hb1, fun hu => ?_⟩
  have hu' := hu
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at hu'
  obtain ⟨-, hu0, hinv⟩ := hu'
  unfold Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra at hloc
  rcases hloc (a * (a + b)⁻¹) (mul_mem ha1 hinv) with h | h
  · apply ha2
    have h2 := isUnitIn_mul h hu
    rwa [mul_assoc, inv_mul_cancel₀ hu0, mul_one] at h2
  · apply hb2
    have e : b * (a + b)⁻¹ = 1 - a * (a + b)⁻¹ := by
      rw [eq_sub_iff_add_eq, ← add_mul, add_comm b a, mul_inv_cancel₀ hu0]
    rw [← e] at h
    have h2 := isUnitIn_mul h hu
    rwa [mul_assoc, inv_mul_cancel₀ hu0, mul_one] at h2

theorem sum_mem_nonunits [Desingularization.PerfectBaseField k] (hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) {ι : Type*} (s : Finset ι) (f : ι → M)
    (h : ∀ i ∈ s, f i ∈ _root_.Desingularization.LogRegularModels.nonUnits R) : (∑ i ∈ s, f i) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.sum_empty]
    unfold _root_.Desingularization.LogRegularModels.nonUnits
    rw [Set.mem_ofPred_eq]
    refine ⟨zero_mem _, fun h0 => ?_⟩
    unfold _root_.Desingularization.LogRegularModels.IsUnitIn at h0
    exact h0.2.1 rfl
  · intro i s hi ih h
    rw [Finset.sum_insert hi]
    exact add_mem_nonUnits_aux hloc (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end

theorem single_mem_cone (Ch : ToricChart k K) (j : Fin Ch.dim) : Pi.single j 1 ∈ Ch.exponentCone := by
  simp only [ToricChart.exponentCone, Set.mem_ofPred_eq]
  intro i _
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

namespace OverPoint
variable {R1 R0 : Subalgebra k K} (o : OverPoint F Wd C R1 R0) (Ch : ToricChart k K)

noncomputable def invertedIndices : Finset (Fin Ch.dim) := by
  classical exact Finset.univ.filter (fun j : Fin Ch.dim => (j : ℕ) < Ch.numPolynomialCoords ∧ _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra (gradedMonomial F Ch (Pi.single j 1)))

theorem mem_invertedIndices_iff {j : Fin Ch.dim} : j ∈ o.invertedIndices Ch ↔ (j : ℕ) < Ch.numPolynomialCoords ∧ _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra (gradedMonomial F Ch (Pi.single j 1)) := by
  simp only [invertedIndices, Finset.mem_filter, Finset.mem_univ, true_and]

variable {Ch} (hadj : Wd.minus = C ∨ Wd.plus = C) (hd : _root_.Desingularization.LogRegularModels.Dominates R1 R0) (hCh : Ch.IsChartAt F Wd R0)
include hadj hd hCh

theorem gradedMonomial_mem_of_mem_cone [Desingularization.PerfectBaseField k] {m : Fin Ch.dim → ℤ} (hm : m ∈ Ch.exponentCone) : gradedMonomial F Ch m ∈ o.localAlgebra := by
  have hle : R0 ≤ F.degreeZero o.localAlgebra := by
    unfold _root_.Desingularization.LogRegularModels.Dominates at hd
    rw [o.contraction_localAlgebra]
    exact hd.1
  exact _root_.Desingularization.WeakFactorization.ChamberCharts.gradedMonomial_mem_of_mem_cone hCh
    (mem_wall_of_mem_chamber hadj o.localAlgebra_mem_chamber) hle hm

theorem gradedMonomial_mem [Desingularization.PerfectBaseField k] {m : Fin Ch.dim → ℤ} (hm : m ∈ Ch.invertedCone (o.invertedIndices Ch)) : gradedMonomial F Ch m ∈ o.localAlgebra := by
  classical
  have hm' : (m - ∑ j ∈ o.invertedIndices Ch, m j • Pi.single j (1 : ℤ)) ∈ Ch.exponentCone := by
    simp only [ToricChart.invertedCone, Set.mem_ofPred_eq] at hm
    simp only [ToricChart.exponentCone, Set.mem_ofPred_eq]
    intro i hi
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq]
    split_ifs with h
    · simp
    · simpa using hm i hi h
  have key : m = (m - ∑ j ∈ o.invertedIndices Ch, m j • Pi.single j (1 : ℤ)) +
      ∑ j ∈ o.invertedIndices Ch, m j • Pi.single j (1 : ℤ) := (sub_add_cancel _ _).symm
  rw [key, gradedMonomial_add, gradedMonomial_sum]
  refine mul_mem (o.gradedMonomial_mem_of_mem_cone hadj hd hCh hm') ?_
  have hu : _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra
      (∏ j ∈ o.invertedIndices Ch, gradedMonomial F Ch (m j • Pi.single j (1 : ℤ))) :=
    isUnitIn_prod _ _ fun j hj => by
      rw [gradedMonomial_zsmul_aux]
      exact isUnitIn_zpow_aux ((o.mem_invertedIndices_iff Ch).1 hj).2 _
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at hu
  exact hu.1

theorem neg_mem_invertedCone_of_isUnitIn [Desingularization.PerfectBaseField k] {m : Fin Ch.dim → ℤ} (hm : m ∈ Ch.invertedCone (o.invertedIndices Ch)) (hu : _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra (gradedMonomial F Ch m)) :
    -m ∈ Ch.invertedCone (o.invertedIndices Ch) := by
  have hm0 := hm
  simp only [ToricChart.invertedCone, Set.mem_ofPred_eq] at hm ⊢
  intro i hi hni
  by_contra hlt
  have hpos : 0 < m i := by
    simp only [Pi.neg_apply] at hlt
    omega
  have hsub : m - Pi.single i (1 : ℤ) ∈ Ch.invertedCone (o.invertedIndices Ch) := by
    simp only [ToricChart.invertedCone, Set.mem_ofPred_eq]
    intro j hj hnj
    have hmj := hm j hj hnj
    simp only [Pi.sub_apply, Pi.single_apply]
    split_ifs with h
    · subst h
      omega
    · omega
  have hsplit : gradedMonomial F Ch m =
      gradedMonomial F Ch (Pi.single i 1) * gradedMonomial F Ch (m - Pi.single i 1) := by
    rw [← gradedMonomial_add]
    congr 1
    abel
  have he : gradedMonomial F Ch (Pi.single i 1) ∈ o.localAlgebra :=
    o.gradedMonomial_mem_of_mem_cone hadj hd hCh (single_mem_cone Ch i)
  have hr := o.gradedMonomial_mem hadj hd hCh hsub
  rw [hsplit] at hu
  exact hni ((o.mem_invertedIndices_iff Ch).2 ⟨hi, isUnitIn_of_mul_left he hr hu⟩)

end OverPoint

end Desingularization.WeakFactorization.ChamberCharts
