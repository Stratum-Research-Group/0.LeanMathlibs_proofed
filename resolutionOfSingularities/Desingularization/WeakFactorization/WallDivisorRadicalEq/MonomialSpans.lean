import Desingularization.WeakFactorization.WallDivisorRadicalEq.WeightedMonomials
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.WallDivisorRadicalEq
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.RadicalsAndLocalization

universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

def monomialGenerators (F : GradedExtension k K L) (C : ToricChart k K) (R0 : Subalgebra k K) : Set L :=
  {x | ∃ r ∈ R0, ∃ m ∈ C.exponentCone, x = F.embedding r * liftedMonomial F C m}

def monomialSpan (F : GradedExtension k K L) (C : ToricChart k K) (R0 : Subalgebra k K) : Submodule k L :=
  Submodule.span k (monomialGenerators F C R0)

theorem add_mem_cone {C : ToricChart k K} {a b : Fin C.dim → ℤ} (ha : a ∈ C.exponentCone) (hb : b ∈ C.exponentCone) : a + b ∈ C.exponentCone := by
  intro j hj
  simp only [Pi.add_apply]
  exact add_nonneg (ha j hj) (hb j hj)

theorem zero_mem_cone (C : ToricChart k K) : (0 : Fin C.dim → ℤ) ∈ C.exponentCone := by
  intro j _
  exact le_refl 0

theorem boundaryExponent_mem_cone (C : ToricChart k K) : _root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent C ∈ C.exponentCone := by
  intro j _
  simp only [_root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent]
  split_ifs <;> norm_num

section
variable {F : GradedExtension k K L} {C : ToricChart k K} {R0 : Subalgebra k K}

theorem monomialGenerators_mul_mem {x y : L} (hx : x ∈ monomialGenerators F C R0) (hy : y ∈ monomialGenerators F C R0) : x * y ∈ monomialGenerators F C R0 := by
  obtain ⟨r, hr, m, hm, rfl⟩ := hx
  obtain ⟨r', hr', m', hm', rfl⟩ := hy
  refine ⟨r * r', R0.mul_mem hr hr', m + m', add_mem_cone hm hm', ?_⟩
  rw [liftedMonomial_add, map_mul]
  ring

theorem monomialSpan_mul_mem {x y : L} (hx : x ∈ monomialSpan F C R0) (hy : y ∈ monomialSpan F C R0) : x * y ∈ monomialSpan F C R0 := by
  unfold monomialSpan at *
  induction hx using Submodule.span_induction with
  | mem x hx' =>
    induction hy using Submodule.span_induction with
    | mem y hy' => exact Submodule.subset_span (monomialGenerators_mul_mem hx' hy')
    | zero => simp
    | add y z _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
    | smul c y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
  | zero => simp
  | add x z _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
  | smul c x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h

theorem algebraMap_mem_monomialSpan {r : K} (hr : r ∈ R0) : F.embedding r ∈ monomialSpan F C R0 := by
  refine Submodule.subset_span ⟨r, hr, 0, zero_mem_cone C, ?_⟩
  rw [liftedMonomial_zero, mul_one]

theorem liftedMonomial_mem_monomialSpan {m : Fin C.dim → ℤ} (hm : m ∈ C.exponentCone) : liftedMonomial F C m ∈ monomialSpan F C R0 := by
  refine Submodule.subset_span ⟨1, R0.one_mem, m, hm, ?_⟩
  rw [map_one, one_mul]

theorem one_mem_monomialSpan : (1 : L) ∈ monomialSpan F C R0 := by
  simpa using algebraMap_mem_monomialSpan (F := F) (C := C) (R0 := R0) R0.one_mem

theorem span_mem_monomialSpan {l : ℤ} {h : K} (hh : h ∈ _root_.Desingularization.LogRegularModels.spanIn R0 (C.monomial '' {m | m ∈ C.exponentCone ∧ C.weight m = l})) :
    F.embedding h * F.gradingElement ^ l ∈ monomialSpan F C R0 := by
  simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hh
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, ⟨hm, hw⟩, rfl⟩ := hx
    have := liftedMonomial_mem_monomialSpan (F := F) (R0 := R0) hm
    rwa [liftedMonomial, hw] at this
  | zero => simp
  | add x y _ _ h1 h2 => rw [map_add, add_mul]; exact add_mem h1 h2
  | smul c x _ h =>
    rw [show c • x = (c : K) * x from rfl, map_mul, mul_assoc]
    exact monomialSpan_mul_mem (algebraMap_mem_monomialSpan c.2) h

theorem mem_monomialSpan_of_mem_chart {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {Wd : Wall F Y I} (hAa : C.SpansWeightIdeals F Wd R0)
    {A : Subalgebra k L} (hA : A ∈ Wd.charts) (hR0 : R0 ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A)) {a : L} (ha : a ∈ A) :
    a ∈ monomialSpan F C R0 := by
  have hinv : F.grading.IsInvariant A := (Wd.cover.2.1 A hA).2.1
  have ha' := hinv (show a ∈ Subalgebra.toSubmodule A from ha)
  refine (iSup_le fun l x hx => ?_ : (⨆ l, F.grading.pc l ⊓ Subalgebra.toSubmodule A) ≤ monomialSpan F C R0) ha'
  · obtain ⟨hxl, hxA⟩ := Submodule.mem_inf.mp hx
    have hl : l = fun _ => l 0 := funext fun i => by rw [Subsingleton.elim i 0]
    rw [hl] at hxl
    obtain ⟨g, rfl⟩ := (F.mem_grading_iff (l 0) x).mp hxl
    apply span_mem_monomialSpan
    rw [← hAa (l 0)]
    simp only [weightIdeal, _root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe]
    exact Submodule.subset_span ⟨A, hA, hR0, Algebra.subset_adjoin (Or.inr hxA)⟩

end

end Desingularization.WeakFactorization.WallDivisorRadicalEq
