import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.GoodCenterHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

namespace ChartsWhenGaussPointHasSupport
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem dominates_trans {R₁ R₂ R₃ : Subalgebra vk.integer K} (h₁ : Dominates R₁ R₂) (h₂ : Dominates R₂ R₃) :
    Dominates R₁ R₃ := ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

theorem isLocalSubalgebra_of_mem (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hV : CommutativeAlgebra.VarietyProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {R : Subalgebra vk.integer K}
    (hR : R ∈ X) : CommutativeAlgebra.IsLocalSubalgebra R := by
  obtain ⟨A, -, hA, -⟩ := hV.pt hX hR
  exact (hB.spec_iff.1 hA).1

theorem isOpenSubspace_self (hV : CommutativeAlgebra.VarietyProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) : IsOpenSubspace X X :=
  ⟨subset_rfl, fun _ hR => hV.pt hX hR⟩

theorem isUnitIn_of_dominates {R S : Subalgebra vk.integer K} (h : Dominates S R) {f : K} (hf : f ∈ R) (hu : IsUnitIn S f) : IsUnitIn R f := by
  by_contra hn
  have hmem : f ∈ nonunitsIn R := ⟨hf, hn⟩
  exact (h.2 hmem).2 hu

theorem pullback_eq_of_mem (hI : CommutativeAlgebra.IdealSheafProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {J : IdealSheaf vk K} (hJ : IsCoherentIdealSheaf X J)
    {R : Subalgebra vk.integer K} (hR : R ∈ X) : pullback X J R = J R := hI.pull_self hX hJ hR
end
end ChartsWhenGaussPointHasSupport
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups

namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

theorem span_singleton_one (R : Subalgebra vk.integer K) : span R {(1 : K)} = (R : Set K) := by
  ext x
  simp only [span, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    simpa [Subalgebra.smul_def] using a.2
  · intro hx
    exact ⟨⟨x, hx⟩, by simp [Subalgebra.smul_def]⟩

theorem isPrincipalAt_oneIdeal (R : Subalgebra vk.integer K) : IsPrincipalAt CommutativeAlgebra.oneIdeal R := ⟨1, (span_singleton_one R).symm⟩

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport
