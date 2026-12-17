import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.NormalizedBlowupDomination
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.LocalizationPreservesStructure
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem mem_variety_and_one_mem_of_one_mem_pullback (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hN : NormalizedBlowupProperties vk) (A : LocalizedFrame vk) {J φ : IdealSheaf vk A.K}
    {F' : EquivariantVarietyWithBoundary vk A.K A.j} (hop : F'.X ⊆ normalizedBlowup A.variety J) (hJ : IsCoherentIdealSheaf A.variety J) (hφ : IsCoherentIdealSheaf A.variety φ)
    (hiso : IsIsomorphismOffZeroLocus A φ J) {R : Subalgebra vk.integer A.K} (hR : R ∈ F'.X) (h1 : (1 : A.K) ∈ pullback A.variety φ R) :
    R ∈ A.variety ∧ (1 : A.K) ∈ φ R := by
  obtain ⟨hRl, R₁, hR₁, hd⟩ := isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup hB (hop hR)
  have h1' := one_mem_of_one_mem_pullback_of_dominates hB hV hI A.F.var hφ hRl hR₁ hd h1
  have heq : R = R₁ := hV.dom_eq (hN.var A.F.var hJ).1 (hop hR) (hiso R₁ hR₁ h1') hRl (dominates_refl R) hd
  subst heq
  exact ⟨hR₁, h1'⟩

theorem one_mem_pullback_of_one_mem (hI : IdealSheafProperties vk) (A : LocalizedFrame vk) {φ : IdealSheaf vk A.K} (hφ : IsCoherentIdealSheaf A.variety φ) {R : Subalgebra vk.integer A.K}
    (hR : R ∈ A.variety) (h1 : (1 : A.K) ∈ φ R) : (1 : A.K) ∈ pullback A.variety φ R := by
  rw [hI.pull_self A.F.var hφ hR]
  exact h1

theorem boundaryIdeal_eq_of_isLocalization (hI : IdealSheafProperties vk) (A : LocalizedFrame vk) {J : IdealSheaf vk A.K} {F' : EquivariantVarietyWithBoundary vk A.K A.j} {c' : PresentationChain F' F'.X}
    (hL : IsLocalization A.F F' A.c c' J) {R : Subalgebra vk.integer A.K} (hR : R ∈ F'.X) (hRX : R ∈ A.variety) :
    F'.π R = A.F.π R := by
  rw [hL.π_eq R hR, hI.pull_self A.F.var A.F.idl hRX]

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.LocalizationPreservesStructure
