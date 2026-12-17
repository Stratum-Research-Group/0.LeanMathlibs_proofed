import Desingularization.WeakFactorization.ToricTowers.TowerHypotheses
import Desingularization.WeakFactorization.TorusChart.CenterTransversality.TowerPoints
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.TorusChart.CenterTransversality

universe u

namespace SpanUnit
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_span_of_le {R R' : Subalgebra k K} (h : R ≤ R') {S : Set K} {y : K} (hy : y ∈ _root_.Desingularization.LogRegularModels.spanIn R S) :
    y ∈ _root_.Desingularization.LogRegularModels.spanIn R' S := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact (Submodule.span R' S).zero_mem
  | add a b _ _ ha hb => exact (Submodule.span R' S).add_mem ha hb
  | smul r a _ ha =>
    have hr : (r : K) ∈ R' := h r.2
    have : r • a = (⟨(r : K), hr⟩ : R') • a := rfl
    rw [this]
    exact (Submodule.span R' S).smul_mem _ ha

theorem exists_unit_of_one_mem_span {R : Subalgebra k K} (hR : IsLocalRing R) {S : Set K} (hS : S ⊆ R)
    (h : (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R S) : ∃ s ∈ S, _root_.Desingularization.LogRegularModels.IsUnitIn R s := by
  haveI := hR
  by_contra hne
  have hsub : S ⊆ (Submodule.map (Algebra.linearMap R K) (IsLocalRing.maximalIdeal R) : Set K) := by
    intro s hs
    refine ⟨⟨s, hS hs⟩, ?_, rfl⟩
    change (⟨s, hS hs⟩ : R) ∈ IsLocalRing.maximalIdeal R
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨u, hu⟩
    apply hne
    refine ⟨s, hs, ?_⟩
    have hmul : s * ((u⁻¹ : Rˣ) : R) = 1 := by
      have := congrArg (fun z : R => (z : K)) u.mul_inv
      simpa [hu] using this
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp at hmul
    refine ⟨hS hs, hs0, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right hmul]
    exact ((u⁻¹ : Rˣ) : R).2
  have hle : Submodule.span R S ≤ Submodule.map (Algebra.linearMap R K) (IsLocalRing.maximalIdeal R) :=
    Submodule.span_le.mpr hsub
  obtain ⟨a, ha, ha1⟩ := hle h
  have : a = 1 := Subtype.ext (by simpa using ha1)
  rw [this] at ha
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr ha)

theorem one_mem_span_of_unit {R : Subalgebra k K} {S : Set K} {s : K} (hs : s ∈ S) (hu : _root_.Desingularization.LogRegularModels.IsUnitIn R s) :
    (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R S := by
  obtain ⟨_, hs0, hinv⟩ := hu
  have h1 : (1 : K) = (⟨s⁻¹, hinv⟩ : R) • s := by
    change (1 : K) = s⁻¹ * s
    exact (inv_mul_cancel₀ hs0).symm
  show (1 : K) ∈ Submodule.span R S
  rw [h1]
  exact (Submodule.span R S).smul_mem _ (Submodule.subset_span hs)

theorem isLocal_map_of_isLocal {L : Type u} [Field L] [Algebra k L] (F : GradedExtension k K L) {R : Subalgebra k L}
    (h : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (F.degreeZero R) := by
  intro x hx
  have hx' : F.embedding x ∈ R := hx
  have key : ∀ z : K, _root_.Desingularization.LogRegularModels.IsUnitIn R (F.embedding z) →
      _root_.Desingularization.LogRegularModels.IsUnitIn (F.degreeZero R) z := by
    intro z ⟨hz, hz0, hzi⟩
    refine ⟨hz, fun h0 => hz0 (by simp [h0]), ?_⟩
    show F.embedding z⁻¹ ∈ R
    rw [map_inv₀]
    exact hzi
  rcases h _ hx' with hu | hu
  · exact Or.inl (key x hu)
  · refine Or.inr (key (1 - x) ?_)
    simpa [map_sub, map_one] using hu

end SpanUnit

end Desingularization.WeakFactorization.ToricTowers
