import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CellDecompositions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators

namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PrincipalMonomialIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem dominates_trans {a b c : Subalgebra vk.integer K} (h₁ : Dominates a b) (h₂ : Dominates b c) : Dominates a c :=
  ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

theorem span_subset_span_of_le {R₁ R₂ : Subalgebra vk.integer K} (h : R₁ ≤ R₂) (S : Set K) :
    span R₁ S ⊆ span R₂ S := by
  intro x hx
  simp only [span, SetLike.mem_coe] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul r x _ hx =>
    have e : r • x = (⟨(r : K), h r.2⟩ : R₂) • x := by simp [Subalgebra.smul_def]
    rw [e]; exact Submodule.smul_mem _ _ hx

theorem submoduleSpan_span_eq_span_of_le {R O : Subalgebra vk.integer K} (h : R ≤ O) (X : Set K) :
    Submodule.span O (span R X) = Submodule.span O X := by
  refine le_antisymm ?_ (Submodule.span_mono ?_)
  · rw [Submodule.span_le]; exact span_subset_span_of_le h X
  · intro x hx; exact (Submodule.subset_span hx : x ∈ Submodule.span R X)

theorem span_setOfMul_eq_mul (O : Subalgebra vk.integer K) (X Y : Set K) :
    Submodule.span O {f | ∃ a ∈ X, ∃ b ∈ Y, f = a * b} = Submodule.span O X * Submodule.span O Y := by
  rw [Submodule.span_mul_span]
  congr 1
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩

theorem mem_span_singleton {R : Subalgebra vk.integer K} {f g : K} : f ∈ span R {g} ↔ ∃ a ∈ R, f = a * g := by
  simp only [span, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, by simp [Subalgebra.smul_def]⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, ha⟩, by simp [Subalgebra.smul_def]⟩

theorem principalIdealSheaf_mul (a b : K) : idealMul (Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.principalIdeal (vk := vk) a) (Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.principalIdeal b) = Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.principalIdeal (a * b) := by
  funext R
  simp only [idealMul, Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.principalIdeal]
  apply le_antisymm
  · show span R _ ⊆ span R _
    simp only [span]
    intro x hx
    rw [SetLike.mem_coe] at hx ⊢
    refine (Submodule.span_le.2 ?_) hx
    rintro f ⟨a', ha', b', hb', rfl⟩
    obtain ⟨r, hr, rfl⟩ := mem_span_singleton.1 ha'
    obtain ⟨s, hs, rfl⟩ := mem_span_singleton.1 hb'
    have : r * a * (s * b) = (r * s) * (a * b) := by ring
    rw [SetLike.mem_coe, this]
    exact (mem_span_singleton (R := R)).2 ⟨r * s, R.mul_mem hr hs, rfl⟩
  · show span R _ ⊆ span R _
    simp only [span]
    intro x hx
    rw [SetLike.mem_coe] at hx ⊢
    refine (Submodule.span_le.2 ?_) hx
    rintro f hf
    rw [Set.mem_singleton_iff] at hf
    subst hf
    exact Submodule.subset_span ⟨a, Submodule.subset_span rfl, b, Submodule.subset_span rfl, rfl⟩

theorem principalIdealSheaf_one : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.principalIdeal (vk := vk) (1 : K) = fun R : Subalgebra vk.integer K => (R : Set K) := by
  funext R
  ext x
  simp only [Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.principalIdeal]
  rw [mem_span_singleton]
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa using ha
  · intro hx; exact ⟨x, hx, by ring⟩
end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PrincipalMonomialIdeals
