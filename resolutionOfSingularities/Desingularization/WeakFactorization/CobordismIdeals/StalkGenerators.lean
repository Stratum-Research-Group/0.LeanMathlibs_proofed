import Desingularization.WeakFactorization.CobordismIdeals.ConditionsWithBoundary
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.CobordismIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ _root_.Desingularization.LogRegularModels.spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Set.mem_union_left _ hx)

theorem span_subset_ring {R : Subalgebra k K} {S : Set K} (hS : S ⊆ R) : _root_.Desingularization.LogRegularModels.spanIn R S ⊆ (R : Set K) := by
  intro x hx
  have hx' : x ∈ Submodule.span R S := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact R.zero_mem
  | add y z _ _ hy hz => exact R.add_mem hy hz
  | smul r y _ hy =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact R.mul_mem r.2 hy

theorem exists_generators_of_stalk {Y : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y J) {R : Subalgebra k K}
    (hR : R ∈ Y) : ∃ S : Set K, S ⊆ (R : Set K) ∧ J R = _root_.Desingularization.LogRegularModels.spanIn R S := by
  obtain ⟨⟨s, -, -, hchart, hYeq⟩, -⟩ := hY
  have hR' := hR
  rw [hYeq] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hAs, hRA⟩ := hR'
  have hsub : _root_.Desingularization.LogRegularModels.spec A ⊆ Y := by
    rw [hYeq]
    exact Set.subset_biUnion_of_mem (u := fun B => _root_.Desingularization.LogRegularModels.spec B) hAs
  obtain ⟨S, -, hSA, -, hJR⟩ := hJ A (hchart A hAs) hsub
  exact ⟨S, fun x hx => le_of_mem_spec hRA (hSA hx), hJR R hRA⟩

theorem stalk_subset_ring {Y : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y J) {R : Subalgebra k K}
    (hR : R ∈ Y) : J R ⊆ (R : Set K) := by
  obtain ⟨S, hS, hJR⟩ := exists_generators_of_stalk hY hJ hR
  rw [hJR]
  exact span_subset_ring hS

theorem mul_ideal_subset_left_and_right {Y : _root_.Desingularization.LogRegularModels.Model k K} {I D₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (hI : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I) (hD : _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y D₂)
    {R : Subalgebra k K} (hR : R ∈ Y) : Desingularization.SemistableReduction.BallPresentations.mulIdeal I D₂ R ⊆ I R ∧ Desingularization.SemistableReduction.BallPresentations.mulIdeal I D₂ R ⊆ D₂ R := by
  have hIsub := stalk_subset_ring hY hI hR
  have hDsub := stalk_subset_ring hY hD hR
  obtain ⟨S, -, hIR⟩ := exists_generators_of_stalk hY hI hR
  obtain ⟨T, -, hDR⟩ := exists_generators_of_stalk hY hD hR
  constructor
  · intro x hx
    have hx' : x ∈ Submodule.span R {f | ∃ a ∈ I R, ∃ b ∈ D₂ R, f = a * b} := hx
    have key : {f | ∃ a ∈ I R, ∃ b ∈ D₂ R, f = a * b} ⊆ (Submodule.span R S : Set K) := by
      rintro f ⟨a, ha, b, hb, rfl⟩
      have ha' : a ∈ Submodule.span R S := by rw [hIR] at ha; exact ha
      have hab : a * b = (⟨b, hDsub hb⟩ : R) • a := by
        rw [Subalgebra.smul_def, smul_eq_mul]
        exact mul_comm a b
      rw [hab]
      exact Submodule.smul_mem _ _ ha'
    rw [hIR]
    exact Submodule.span_le.mpr key hx'
  · intro x hx
    have hx' : x ∈ Submodule.span R {f | ∃ a ∈ I R, ∃ b ∈ D₂ R, f = a * b} := hx
    have key : {f | ∃ a ∈ I R, ∃ b ∈ D₂ R, f = a * b} ⊆ (Submodule.span R T : Set K) := by
      rintro f ⟨a, ha, b, hb, rfl⟩
      have hb' : b ∈ Submodule.span R T := by rw [hDR] at hb; exact hb
      have hab : a * b = (⟨a, hIsub ha⟩ : R) • b := by
        rw [Subalgebra.smul_def, smul_eq_mul]
      rw [hab]
      exact Submodule.smul_mem _ _ hb'
    rw [hDR]
    exact Submodule.span_le.mpr key hx'

theorem pull_mono {Y : _root_.Desingularization.LogRegularModels.Model k K} {J J' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (h : ∀ R ∈ Y, J R ⊆ J' R) (R0 : Subalgebra k K) :
    _root_.Desingularization.LogRegularModels.pullback Y J R0 ⊆ _root_.Desingularization.LogRegularModels.pullback Y J' R0 := by
  have hsub : {f | ∃ R ∈ Y, _root_.Desingularization.LogRegularModels.Dominates R0 R ∧ f ∈ J R} ⊆
      {f | ∃ R ∈ Y, _root_.Desingularization.LogRegularModels.Dominates R0 R ∧ f ∈ J' R} := by
    rintro f ⟨R, hRY, hd, hf⟩
    exact ⟨R, hRY, hd, h R hRY hf⟩
  intro x hx
  have hx' : x ∈ Submodule.span R0 {f | ∃ R ∈ Y, _root_.Desingularization.LogRegularModels.Dominates R0 R ∧ f ∈ J R} := hx
  exact Submodule.span_mono hsub hx'

end

variable (k : Type u) [Field k]

theorem mul_unit_left : UnitOfProductPullback k := by
  unfold UnitOfProductPullback
  intro K L _ _ _ _ F Y I D₂ hY hI hD R h1
  have hmono : ∀ J J' : _root_.Desingularization.LogRegularModels.IdealSheaf k K, (∀ R' ∈ Y, J R' ⊆ J' R') →
      F.pullbackIdeal Y J R ⊆ F.pullbackIdeal Y J' R := by
    intro J J' hJJ x hx
    unfold GradedExtension.pullbackIdeal _root_.Desingularization.LogRegularModels.spanIn at hx ⊢
    exact Submodule.span_mono (Set.image_mono (pull_mono hJJ (F.degreeZero R))) hx
  exact ⟨hmono _ _ (fun R' hR' => (mul_ideal_subset_left_and_right hY hI hD hR').1) h1,
    hmono _ _ (fun R' hR' => (mul_ideal_subset_left_and_right hY hI hD hR').2) h1⟩

end Desingularization.WeakFactorization.CobordismIdeals
