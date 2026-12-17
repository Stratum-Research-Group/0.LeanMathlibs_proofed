import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ChartAlgebraHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationFromCoherence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.GradedCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.VarietyProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IdealSheaves
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.NormalizedBlowupSeparatedModification
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

namespace NormalizedBlowupProperties
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isAffineChart_normalizedBlowupChart (hnf : NormalizationFinite vk) {A : Subalgebra vk.integer K} {S : Set K} {s : K} (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) (hS : S.Finite) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart (normalizedBlowupChart A S s) :=
  (hnf (adjoin_div_fg s hA.1 hS) (isFractionSubalgebra_mono (fun x hx => Algebra.subset_adjoin (Or.inl hx)) hA.2.1)).1

theorem isSeparatedVariety_normalizedBlowup (hb : SpecLocalizationProperties vk) (hv : VarietyProperties vk) (hi : IdealSheafProperties vk) (hnf : NormalizationFinite vk)
    {W : ModelSpace vk K} {J : IdealSheaf vk K} (hW : IsSeparatedVariety W) (hJ : IsCoherentIdealSheaf W J) : IsSeparatedVariety (normalizedBlowup W J) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨s, hs, hsne, hch, hWe⟩ := hW.1
    have hsub : ∀ A ∈ s, spec A ⊆ W := fun A hA x hx => by rw [hWe]; exact Set.mem_biUnion hA hx
    choose! S hS using fun A hA => hJ A (hch A hA) (hsub A hA)
    refine ⟨{B | ∃ A ∈ s, ∃ t ∈ S A, t ≠ 0 ∧ B = normalizedBlowupChart A (S A) t}, ?_, ?_, ?_, ?_⟩
    · refine (hs.biUnion fun A hA => (hS A hA).1.image (normalizedBlowupChart A (S A))).subset ?_
      rintro _ ⟨A, hA, t, ht, -, rfl⟩
      exact Set.mem_biUnion hA ⟨t, ht, rfl⟩
    · obtain ⟨A, hA⟩ := hsne
      obtain ⟨t, ht, ht0⟩ := (hS A hA).2.2.1
      exact ⟨_, A, hA, t, ht, ht0, rfl⟩
    · rintro _ ⟨A, hA, t, -, -, rfl⟩
      exact isAffineChart_normalizedBlowupChart hnf (hch A hA) (hS A hA).1
    · ext R'; constructor
      · intro h
        obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := id h
        rw [hWe] at hR
        obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
        obtain ⟨t, ht, ht0, h1⟩ := exists_mem_spec_normalizedBlowupChart_of_mem hb hv hW (hsub A hA) (hS A hA).2.2.2 h ((le_of_mem_spec hRA).trans hd.1)
        exact Set.mem_iUnion₂.2 ⟨_, ⟨A, hA, t, ht, ht0, rfl⟩, h1⟩
      · intro h
        obtain ⟨B, ⟨A, hA, t, ht, ht0, rfl⟩, h1⟩ := Set.mem_iUnion₂.1 h
        exact (mem_normalizedBlowup_of_mem_spec_normalizedBlowupChart hb (hsub A hA) (hS A hA).2.2.2 ht ht0 h1).1
  · intro R₁ h₁ R₂ h₂ O hO hd₁ hd₂
    obtain ⟨R, hR, -, -, -, -, -, -, hR₁⟩ := id h₁
    obtain ⟨R', hR', -, -, -, -, -, -, hR₂⟩ := id h₂
    have e : R = R' := hW.2 R hR R' hR' O hO (dominates_trans hR₁ hd₁) (dominates_trans hR₂ hd₂)
    subst e
    obtain ⟨-, -, T, -, -, hT⟩ := hi.at_pt (isOpenSubspace_self hv hW) hJ hR
    obtain ⟨s₁, hs₁, hs10, k₁⟩ := (mem_normalizedBlowup_le_iff_of_eq_span hb hv hi hW hJ hR hT).1 ⟨h₁, hR₁.1⟩
    obtain ⟨s₂, hs₂, hs20, k₂⟩ := (mem_normalizedBlowup_le_iff_of_eq_span hb hv hi hW hJ hR hT).1 ⟨h₂, hR₂.1⟩
    have k₁' := mem_spec_normalizedBlowupChart_of_dominates_common hb hs₁ hs₂ k₁ k₂ hd₁ hd₂ hs10 hs20
    have hOl : IsLocalSubalgebra O := (hb.val hO).1
    exact (hb.centre hOl ((le_of_mem_spec k₂).trans hd₂.1)).unique ⟨k₁', hd₁⟩ ⟨k₂, hd₂⟩

end NormalizedBlowupProperties

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem specLocalizationProperties_of_chartAlgebraHypotheses (hO : ChartAlgebraHypotheses vk) : SpecLocalizationProperties vk := specLocalizationProperties_of_isCoherentAtChartsAndPoints k hO.coh

theorem idealSheafProperties_of_chartAlgebraHypotheses (hO : ChartAlgebraHypotheses vk) : IdealSheafProperties vk :=
  have hB : SpecLocalizationProperties vk := specLocalizationProperties_of_chartAlgebraHypotheses vk hO
  have hG : GradedSubalgebraProperties vk := gradedSubalgebraProperties_of_specLocalizationProperties vk hB
  idealSheafProperties_of_axioms hB hG (varietyProperties vk hB hG) hO.complementOfOpenIsZeroLocus

theorem isSeparatedVariety_normalizedBlowup_of_chartAlgebraHypotheses (hO : ChartAlgebraHypotheses vk) {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} {J : IdealSheaf vk K}
    (hW : IsSeparatedVariety W) (hJ : IsCoherentIdealSheaf W J) : IsSeparatedVariety (normalizedBlowup W J) :=
  have hB : SpecLocalizationProperties vk := specLocalizationProperties_of_chartAlgebraHypotheses vk hO
  NormalizedBlowupProperties.isSeparatedVariety_normalizedBlowup hB (varietyProperties vk hB (gradedSubalgebraProperties_of_specLocalizationProperties vk hB)) (idealSheafProperties_of_chartAlgebraHypotheses vk hO) hO.normFin hW hJ

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
