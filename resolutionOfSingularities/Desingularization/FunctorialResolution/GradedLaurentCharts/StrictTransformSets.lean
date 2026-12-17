import Desingularization.FunctorialResolution.GradedLaurentCharts.IdealBlowupChartGrading
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.StrictTransformSets
universe u

section

open AddMonoidAlgebra

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {C : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {c : K} {n : Fin r → ℤ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet_subset (G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet C c n G ⊆ (C : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) :=
  fun _ hx => hx.1

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.mem_span_inter_iff_mem_idealOfSet (G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (y : C) :
    (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Submodule.span C {z | z ∈ G ∧ z ∈ C} ↔ y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet C G := by
  have hset : {z | z ∈ G ∧ z ∈ C} = (C.val : C → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) '' {x : C | (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ G} := by
    ext z
    constructor
    · rintro ⟨hz, hzC⟩
      exact ⟨⟨z, hzC⟩, hz, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, x.2⟩
  rw [hset, show (C.val : C → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = (Algebra.linearMap C (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) : C → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) from rfl,
    Submodule.span_image]
  constructor
  · rintro ⟨y', hy', hyy⟩
    have h : y' = y := Subtype.ext hyy
    rw [← h]
    exact hy'
  · intro hy
    exact ⟨y, hy, rfl⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.subset_strictTransformSet {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hG : G ⊆ (C : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))) :
    G ⊆ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet C c n G := by
  intro x hx
  exact ⟨hG hx, 0, x, Submodule.subset_span ⟨hx, hG hx⟩, by simp⟩

variable (hzC : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ C)
include hzC

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.add_mem_strictTransformSet {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {x y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet C c n G)
    (hy : y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet C c n G) :
    x + y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet C c n G := by
  obtain ⟨hxC, N, a, ha, hxa⟩ := hx
  obtain ⟨hyC, M, b, hb, hyb⟩ := hy
  refine ⟨Subalgebra.add_mem _ hxC hyC, N + M, a * (single n c) ^ M + b * (single n c) ^ N, ?_, ?_⟩
  · have e1 : a * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ M = (⟨_, Subalgebra.pow_mem _ hzC M⟩ : C) • a := by
      rw [Subalgebra.smul_def]; ring
    have e2 : b * (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N = (⟨_, Subalgebra.pow_mem _ hzC N⟩ : C) • b := by
      rw [Subalgebra.smul_def]; ring
    rw [e1, e2]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ ha) (Submodule.smul_mem _ _ hb)
  · rw [← hxa, ← hyb, pow_add]
    ring

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.mul_mem_strictTransformSet {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {a x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (ha : a ∈ C)
    (hx : x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet C c n G) :
    a * x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet C c n G := by
  obtain ⟨hxC, N, b, hb, hxb⟩ := hx
  refine ⟨Subalgebra.mul_mem _ ha hxC, N, a * b, ?_, by rw [mul_assoc, hxb]⟩
  have h : a * b = (⟨a, ha⟩ : C) • b := by
    rw [Subalgebra.smul_def]; rfl
  rw [h]
  exact Submodule.smul_mem _ _ hb

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.mem_idealOfSet_strictTransformSet {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (x : C) :
    x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet C (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet C c n G) ↔ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet C c n G := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact hy
    | zero => exact ⟨Subalgebra.zero_mem _, 0, 0, Submodule.zero_mem _, by simp⟩
    | add y z _ _ hy hz => exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.add_mem_strictTransformSet hzC hy hz
    | smul a y _ hy =>
      rw [smul_eq_mul, Subalgebra.coe_mul]
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.mul_mem_strictTransformSet hzC a.2 hy
  · intro hx
    exact Ideal.subset_span hx

end

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.StrictTransformSets
