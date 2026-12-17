import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ResidueImageGrading
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsResidueFrame
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mem_span_one {R : Subalgebra vk.integer K} {x : K} : x ∈ span R {(1 : K)} ↔ x ∈ R := by
  unfold span
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; simp [Subalgebra.smul_def]
  · intro h; exact ⟨⟨x, h⟩, by simp [Subalgebra.smul_def]⟩

theorem mul_mem_nonunitsIn {R : Subalgebra vk.integer K} {a x : K} (ha : a ∈ R) (hx : x ∈ nonunitsIn R) : a * x ∈ nonunitsIn R := by
  refine ⟨R.mul_mem ha hx.1, fun hu => hx.2 ⟨hx.1, ?_, ?_⟩⟩
  · rintro rfl; exact hu.2.1 (mul_zero a)
  · have ha0 : a ≠ 0 := by rintro rfl; exact hu.2.1 (zero_mul x)
    have e : x⁻¹ = a * (a * x)⁻¹ := by rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
    rw [e]; exact R.mul_mem ha hu.2.2

theorem exists_homogeneous_common_denominator (hG : GradedSubalgebraProperties vk) {j : ℕ} {G : TorusGrading vk K j} {O ξ : Subalgebra vk.integer K} (hO : G.IsHomogeneousSubalgebra O)
    (hξ : ξ ∈ spec O) (s : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → ξ) (hc : ∀ l, (c l : K) ∈ G.pc l) :
    ∃ h ∈ O, IsHomogeneous G h ∧ IsUnitIn ξ h ∧ ∀ l ∈ s, h * (c l : K) ∈ O := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, O.one_mem, ⟨0, G.one⟩, isUnitIn_one ξ, by simp⟩
  | insert a s ha ih =>
    obtain ⟨h, hO', hH, hU, hs⟩ := ih
    obtain ⟨h', hO'', hH', hU', ha'⟩ := hG.denom (S := {(1 : K)}) (x := (c a : K)) hO hξ
      (by rintro f rfl; exact ⟨0, G.one⟩) ⟨a, hc a⟩ (mem_span_one.2 (c a).2)
    refine ⟨h * h', O.mul_mem hO' hO'', ?_, isUnitIn_mul hU hU', ?_⟩
    · obtain ⟨m, hm⟩ := hH; obtain ⟨m', hm'⟩ := hH'; exact ⟨m + m', G.mul _ _ _ _ hm hm'⟩
    · intro l hl
      rcases Finset.mem_insert.1 hl with rfl | hl
      · rw [mul_assoc]; exact O.mul_mem hO' (mem_span_one.1 ha')
      · rw [mul_comm h h', mul_assoc]; exact O.mul_mem hO'' (hs l hl)

theorem span_inter_nonunitsIn_eq (hB : SpecLocalizationProperties vk) {O ξ : Subalgebra vk.integer K} (hOξ : O ≤ ξ) (hloc : CommutativeAlgebra.IsLocalSubalgebra ξ) :
    span O {f | f ∈ O ∧ f ∈ nonunitsIn ξ} = {f | f ∈ O ∧ f ∈ nonunitsIn ξ} := by
  apply Set.Subset.antisymm
  · intro x hx
    unfold span at hx
    induction hx using Submodule.span_induction with
    | mem x h => exact h
    | zero => exact ⟨O.zero_mem, ξ.zero_mem, fun h => h.2.1 rfl⟩
    | add x y _ _ hx hy =>
      refine ⟨O.add_mem hx.1 hy.1, ?_⟩
      rw [← hB.nonU_add hloc]
      exact Submodule.add_mem _ (Submodule.subset_span hx.2) (Submodule.subset_span hy.2)
    | smul a x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      exact ⟨O.mul_mem a.2 hx.1, mul_mem_nonunitsIn (hOξ a.2) hx.2⟩
  · intro x hx; exact Submodule.subset_span hx

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsResidueFrame
