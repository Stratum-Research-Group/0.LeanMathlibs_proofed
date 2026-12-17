import Desingularization.WeakFactorization.RadicalsAndLocalization.RadicalsUnderLocalization
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.WallDivisorRadicalEq
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.RadicalsAndLocalization

universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem mu_ne_zero (F : GradedExtension k K L) : F.gradingElement ≠ 0 := by
  intro h
  exact F.transcendental (h ▸ isAlgebraic_zero)

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ _root_.Desingularization.LogRegularModels.spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

end Desingularization.WeakFactorization.WallDivisorRadicalEq

namespace Desingularization.WeakFactorization.WallDivisorRadical.Chart
open Desingularization.WeakFactorization.WallDivisorRadicalEq
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.RadicalsAndLocalization
universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
variable (C : ToricChart k K)

theorem monomial_add (a b : Fin C.dim → ℤ) : C.monomial (a + b) = C.monomial a * C.monomial b := by
  simp only [ToricChart.monomial, ofAdd_add, map_mul, Units.val_mul]

theorem monomial_zero : C.monomial 0 = 1 := by
  simp only [ToricChart.monomial, ofAdd_zero, map_one, Units.val_one]

theorem weight_add (a b : Fin C.dim → ℤ) : C.weight (a + b) = C.weight a + C.weight b := by
  simp only [ToricChart.weight, map_add]

theorem weight_sub (a b : Fin C.dim → ℤ) : C.weight (a - b) = C.weight a - C.weight b := by
  simp only [ToricChart.weight, map_sub]

theorem weight_zero : C.weight 0 = 0 := by
  simp only [ToricChart.weight, map_zero]

theorem weight_single (j : Fin C.dim) : C.weight (Pi.single j 1) = C.coordWeight j := by
  simp only [ToricChart.weight, ToricChart.weightHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  simp [Pi.single_apply]

def boundaryExponent : Fin C.dim → ℤ := fun i => if (i : ℕ) < C.numBoundaryCoords then 1 else 0

theorem boundaryExponent_eq : boundaryExponent C = ∑ j ∈ Finset.univ.filter (fun j : Fin C.dim => (j : ℕ) < C.numBoundaryCoords), Pi.single j 1 := by
  funext i
  simp only [boundaryExponent, Finset.sum_apply, Pi.single_apply]
  rw [Finset.sum_ite_eq]
  simp

end Desingularization.WeakFactorization.WallDivisorRadical.Chart

namespace Desingularization.WeakFactorization.WallDivisorRadicalEq
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.RadicalsAndLocalization
universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

noncomputable def liftedMonomial (F : GradedExtension k K L) (C : ToricChart k K) (m : Fin C.dim → ℤ) : L := F.embedding (C.monomial m) * F.gradingElement ^ C.weight m

theorem liftedMonomial_add (F : GradedExtension k K L) (C : ToricChart k K) (a b : Fin C.dim → ℤ) : liftedMonomial F C (a + b) = liftedMonomial F C a * liftedMonomial F C b := by
  have hμ : F.gradingElement ≠ 0 := mu_ne_zero F
  rw [liftedMonomial, liftedMonomial, liftedMonomial, _root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.monomial_add, map_mul, _root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.weight_add, zpow_add₀ hμ]
  ring

theorem liftedMonomial_zero (F : GradedExtension k K L) (C : ToricChart k K) : liftedMonomial F C 0 = 1 := by
  simp [liftedMonomial, _root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.monomial_zero, _root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.weight_zero]

theorem prod_liftedMonomial (F : GradedExtension k K L) (C : ToricChart k K) {ι : Type*} (s : Finset ι) (f : ι → Fin C.dim → ℤ) :
    ∏ j ∈ s, liftedMonomial F C (f j) = liftedMonomial F C (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [liftedMonomial_zero]
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, liftedMonomial_add]

theorem prod_boundary_eq_liftedMonomial (F : GradedExtension k K L) (C : ToricChart k K) :
    (∏ j ∈ Finset.univ.filter (fun j : Fin C.dim => (j : ℕ) < C.numBoundaryCoords), F.embedding (C.monomial (Pi.single j 1)) * F.gradingElement ^ C.coordWeight j)
      = liftedMonomial F C (_root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent C) := by
  rw [_root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent_eq, ← prod_liftedMonomial]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [liftedMonomial, _root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.weight_single]

theorem gradedPiece_mul_pow_mem {F : GradedExtension k K L} {B : _root_.Desingularization.LogRegularModels.Model k L} {W : _root_.Desingularization.LogRegularModels.Model k K} {charts : Set (Subalgebra k L)}
    (hc : F.IsCover B W charts) {R0 : Subalgebra k K} {R' : Subalgebra k L} (hR' : R' ∈ B)
    (hle : R0 ≤ F.degreeZero R') {l : ℤ} {h : K} (hh : h ∈ weightIdeal F charts l R0) : F.embedding h * F.gradingElement ^ l ∈ R' := by
  obtain ⟨-, -, -, -, -, hB⟩ := hc
  have key : ∀ g : K, (∃ A ∈ charts, R0 ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A) ∧
      F.embedding g * F.gradingElement ^ l ∈ Algebra.adjoin k (⇑F.embedding '' ↑R0 ∪ ↑A)) →
      F.embedding g * F.gradingElement ^ l ∈ R' := by
    rintro g ⟨A, hA, hR0, hg⟩
    have hAR : A ≤ R' := le_of_mem_spec (hB A hA R' hR' ((le_of_mem_spec hR0).trans hle))
    have hsub : Algebra.adjoin k (⇑F.embedding '' ↑R0 ∪ ↑A) ≤ R' := by
      rw [Algebra.adjoin_le_iff]
      rintro x (⟨y, hy, rfl⟩ | hx)
      · exact hle hy
      · exact hAR hx
    exact hsub hg
  unfold weightIdeal _root_.Desingularization.LogRegularModels.spanIn at hh
  rw [SetLike.mem_coe] at hh
  induction hh using Submodule.span_induction with
  | mem x hx => exact key x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, add_mul]; exact R'.add_mem hx hy
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul, mul_assoc]
    exact R'.mul_mem (hle r.2) hx

theorem monomial_mem_of_weight_zero {C : ToricChart k K} {R0 : Subalgebra k K} (hS : C.IsSmoothAt R0) {m : Fin C.dim → ℤ} (hm : m ∈ C.exponentCone)
    (hw : C.weight m = 0) : C.monomial m ∈ R0 := by
  obtain ⟨A0, d, W, -, hR0, -, hP, -⟩ := hS
  refine le_of_mem_spec hR0 (hP (Algebra.subset_adjoin (Or.inl ⟨⟨m, ?_⟩, hm, rfl⟩)))
  exact AddMonoidHom.mem_ker.mpr hw

end Desingularization.WeakFactorization.WallDivisorRadicalEq
