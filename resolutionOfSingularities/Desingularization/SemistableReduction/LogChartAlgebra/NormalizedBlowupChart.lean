import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureAndIdealSheaves
import Desingularization.SemistableReduction.Patching.NormalizedBlowupIntegrallyClosed
namespace Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem le_normalize (A : Subalgebra k K) : A ≤ Desingularization.LogRegularModels.normalization A := fun x hx =>
  mem_normalization_iff.2 (isIntegral_algebraMap (R := A) (x := ⟨x, hx⟩))

theorem isNormal_normalize (hb : SubalgebraSpectrumProperties k) (A : Subalgebra k K) : IsNormal (Desingularization.LogRegularModels.normalization A) := by
  intro x hx
  refine mem_normalization_iff.2 (hb.normal_val.2 fun O hO hAO => ?_)
  refine hb.normal_val.1 hx O hO fun y hy => ?_
  exact hb.normal_val.1 (mem_normalization_iff.1 hy) O hO hAO

theorem normalize_le (hb : SubalgebraSpectrumProperties k) {A B : Subalgebra k K} (h : A ≤ B) (hB : IsNormal B) :
    Desingularization.LogRegularModels.normalization A ≤ B := fun y hy =>
  hB y (hb.normal_val.2 fun O hO hBO => hb.normal_val.1 (mem_normalization_iff.1 hy) O hO (h.trans hBO))

theorem normalize_mono (hb : SubalgebraSpectrumProperties k) {A B : Subalgebra k K} (h : A ≤ B) :
    Desingularization.LogRegularModels.normalization A ≤ Desingularization.LogRegularModels.normalization B :=
  normalize_le hb (h.trans (le_normalize B)) (isNormal_normalize hb B)

theorem le_of_mem_spec {B R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec B) : B ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  exact le_localizationAt B p

theorem isNormal_of_mem_spec {B R : Subalgebra k K} (hB : IsNormal B) (h : R ∈ Desingularization.LogRegularModels.spec B) : IsNormal R := by
  obtain ⟨p, hp, rfl⟩ := h
  exact mem_localizationAt_of_isIntegral hp hB

theorem isUnit_of_dominates {R'' R' : Subalgebra k K} (hd : Desingularization.LogRegularModels.Dominates R' R'') {x : K} (hx : x ∈ R'')
    (hu : Desingularization.LogRegularModels.IsUnitIn R' x) : Desingularization.LogRegularModels.IsUnitIn R'' x := by
  by_contra h
  exact (hd.2 ⟨hx, h⟩).2 hu

theorem le_of_isLocalizationOf_of_dominates {A R R'' R' : Subalgebra k K} (hl : IsLocalizationOf A R) (hA : A ≤ R'') (hR : R ≤ R')
    (hd : Desingularization.LogRegularModels.Dominates R' R'') : R ≤ R'' := by
  intro x hx
  obtain ⟨a, ha, b, hb', hu, rfl⟩ := hl.2 x hx
  have hu' : Desingularization.LogRegularModels.IsUnitIn R'' b := isUnit_of_dominates hd (hA hb') ⟨hR hu.1, hu.2.1, hR hu.2.2⟩
  rw [div_eq_mul_inv]
  exact mul_mem (hA ha) hu'.2.2

theorem eq_of_mem_spec_of_dominates (hb : SubalgebraSpectrumProperties k) {B R'' R' : Subalgebra k K} (h : R' ∈ Desingularization.LogRegularModels.spec B) (hB : B ≤ R'')
    (hd : Desingularization.LogRegularModels.Dominates R' R'') : R' = R'' :=
  le_antisymm (le_of_isLocalizationOf_of_dominates (hb.spec_iff.1 h).2 hB le_rfl hd) hd.1

theorem mul_mem_of_mem_spanIn {R B : Subalgebra k K} (h : R ≤ B) {S : Set K} {c : K}
    (hS : ∀ x ∈ S, x * c ∈ B) {f : K} (hf : f ∈ Desingularization.LogRegularModels.spanIn R S) : f * c ∈ B := by
  unfold Desingularization.LogRegularModels.spanIn at hf
  rw [SetLike.mem_coe] at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ a b => rw [add_mul]; exact add_mem a b
  | smul r x _ a =>
    show ((r : K) * x) * c ∈ B
    rw [mul_assoc]
    exact mul_mem (h r.2) a

theorem div_mem_of_spanIn_eq_singleton {R : Subalgebra k K} {S : Set K} {s : K} (hs : s ≠ 0)
    (h : Desingularization.LogRegularModels.spanIn R S = Desingularization.LogRegularModels.spanIn R {s}) {x : K} (hx : x ∈ S) : x / s ∈ R := by
  have : x ∈ Desingularization.LogRegularModels.spanIn R {s} := by rw [← h]; exact Submodule.subset_span hx
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 this
  rw [← hr]
  show (r : K) * s / s ∈ R
  rw [mul_div_cancel_right₀ _ hs]
  exact r.2

theorem dominates_trans {R1 R2 R3 : Subalgebra k K} (h1 : Desingularization.LogRegularModels.Dominates R2 R1) (h2 : Desingularization.LogRegularModels.Dominates R3 R2) :
    Desingularization.LogRegularModels.Dominates R3 R1 :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem dominates_refl (R : Subalgebra k K) : Desingularization.LogRegularModels.Dominates R R := ⟨le_rfl, le_rfl⟩

theorem spanIn_mono {R R' : Subalgebra k K} (h : R ≤ R') {S : Set K} :
    Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn R' S := by
  intro x hx
  have : x ∈ Submodule.span R' ((Submodule.span R S : Submodule R K) : Set K) :=
    Submodule.subset_span hx
  rwa [span_coe_span_of_le h] at this

theorem subset_spanIn (R : Subalgebra k K) (S : Set K) : S ⊆ Desingularization.LogRegularModels.spanIn R S := Submodule.subset_span

theorem le_normalizedBlowupChart (A : Subalgebra k K) (S : Set K) (s : K) : A ≤ normalizedBlowupChart A S s := fun x hx =>
  le_normalize _ (Algebra.subset_adjoin (Or.inl hx))

theorem div_mem_normalizedBlowupChart (A : Subalgebra k K) {S : Set K} (s : K) {x : K} (hx : x ∈ S) :
    x / s ∈ normalizedBlowupChart A S s :=
  le_normalize _ (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩))

theorem adjoin_union_le {B C : Subalgebra k K} {T : Set K} (h : B ≤ C) (hT : T ⊆ C) :
    Algebra.adjoin k ((B : Set K) ∪ T) ≤ C :=
  Algebra.adjoin_le (Set.union_subset h hT)

theorem normalizedBlowupChart_le (hb : SubalgebraSpectrumProperties k) {A C : Subalgebra k K} {S : Set K} {s : K} (h : A ≤ C) (hC : IsNormal C)
    (hS : ∀ x ∈ S, x / s ∈ C) : normalizedBlowupChart A S s ≤ C :=
  normalize_le hb (adjoin_union_le h (by rintro _ ⟨x, hx, rfl⟩; exact hS x hx)) hC

end Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription
