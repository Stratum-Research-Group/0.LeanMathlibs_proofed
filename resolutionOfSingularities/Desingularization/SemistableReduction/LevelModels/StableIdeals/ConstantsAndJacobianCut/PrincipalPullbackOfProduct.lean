import Desingularization.SemistableReduction.LevelModels.StableIdeals.ConstantsAndJacobianCut.IdealNormPullback
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

theorem span_setMul_eq_coe_mul (S : Subalgebra vk.integer K) (A B : Set K) :
    span S {f | ∃ a ∈ A, ∃ b ∈ B, f = a * b} =
      ((Submodule.span S A * Submodule.span S B : Submodule S K) : Set K) := by
  rw [Submodule.span_mul_span]
  unfold span
  congr 2
  ext f
  simp only [Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩

theorem coe_submoduleSpan_span (S : Subalgebra vk.integer K) (T : Set K) :
    ((Submodule.span S (span S T) : Submodule S K) : Set K) = span S T := by
  unfold span
  rw [Submodule.span_eq]

theorem pullback_principal_of_principal_idealMul (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hI : CommutativeAlgebra.IdealSheafProperties vk) (hV : CommutativeAlgebra.VarietyProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X)
    {I J : IdealSheaf vk K} (hIi : IsCoherentIdealSheaf X I) (hJi : IsCoherentIdealSheaf X J) {S R₀ : Subalgebra vk.integer K} (hloc : CommutativeAlgebra.IsLocalSubalgebra S) (hR₀ : R₀ ∈ X)
    (hd : Dominates S R₀) (hp : IsPrincipalAt (pullback X (idealMul I J)) S) :
    (∃ a, a ≠ 0 ∧ pullback X I S = span S {a}) ∧ (∃ a, a ≠ 0 ∧ pullback X J S = span S {a}) := by
  obtain ⟨g, hg⟩ := hp
  have hg0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨f₁, hf₁, h₁⟩ := exists_mem_ne_zero hI hV hX hIi hR₀
    obtain ⟨f₂, hf₂, h₂⟩ := exists_mem_ne_zero hI hV hX hJi hR₀
    have hm : f₁ * f₂ ∈ idealMul I J R₀ := Submodule.subset_span ⟨f₁, hf₁, f₂, hf₂, rfl⟩
    have hmem := mem_pullback_of_dominates (X := X) hR₀ hd hm
    rw [hg] at hmem
    obtain ⟨r, -, hr⟩ := exists_eq_mul_of_mem_span_singleton hmem
    simp at hr
    rcases hr with hr | hr
    · exact h₁ hr
    · exact h₂ hr
  rw [(hI.pull_ops hX hloc ⟨R₀, hR₀, hd⟩).1] at hg
  unfold idealMul at hg
  rw [span_setMul_eq_coe_mul] at hg
  have hg' : Submodule.span S (pullback X I S) * Submodule.span S (pullback X J S) = Submodule.span S {g} :=
    SetLike.coe_injective hg
  have hpI : ∀ L : IdealSheaf vk K, ((Submodule.span S (pullback X L S) : Submodule S K) : Set K) = pullback X L S :=
    fun L => coe_submoduleSpan_span S _
  refine ⟨?_, ?_⟩
  · obtain ⟨a, ha, h⟩ := hB.princ_factor hloc hg0 hg'
    exact ⟨a, ha, by rw [← hpI I, h]; rfl⟩
  · rw [mul_comm] at hg'
    obtain ⟨a, ha, h⟩ := hB.princ_factor hloc hg0 hg'
    exact ⟨a, ha, by rw [← hpI J, h]; rfl⟩
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport
