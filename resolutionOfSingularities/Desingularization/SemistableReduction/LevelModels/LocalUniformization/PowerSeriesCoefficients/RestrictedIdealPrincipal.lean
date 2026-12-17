import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.RestrictedIdealCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsResidueFrame
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K'] [Algebra k K'] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem isPrincipalAt_restrictIdeal (hB : SpecLocalizationProperties vk) (hI : IdealSheafProperties vk) (hV : VarietyProperties vk) (hRB : NormalizedClosureRestrictionProperties vk)
    (A : LocalizedFrame vk) {ξ : Subalgebra vk.integer A.K} {ρ : ξ →ₐ[vk.integer] K'} {φ : IdealSheaf vk A.K} (hξX : ξ ∈ A.variety) (hρ : IsResidueMap ξ ρ)
    (hφ : A.IsStableIdeal φ) (hφP : ∀ R ∈ A.variety, IsPrincipalAt φ R) (R' : Subalgebra vk.integer K') (hR' : R' ∈ restrictedSpace A.variety ρ) :
    IsPrincipalAt (restrictIdeal A.variety ρ φ) R' := by
  obtain ⟨R, hBel, hspec⟩ := id hR'
  have hloc : CommutativeAlgebra.IsLocalSubalgebra R' := (hB.spec_iff.1 hspec).1
  obtain ⟨-, -, -, -, hform, -⟩ := hRB A.variety ξ ρ A.F.var hξX hρ
  unfold IsPrincipalAt
  rw [hform φ R' R hloc hBel]
  obtain ⟨g, hg⟩ := hφP R hBel.1
  have hgφ : g ∈ φ R := by
    rw [hg]
    exact Submodule.subset_span rfl
  have hgR : g ∈ R := (hI.at_pt (isOpenSubspace_self hV A.F.var) hφ.1.1 hBel.1).1 hgφ
  have hgξ : g ∈ ξ := hBel.2.1 hgR
  refine ⟨ρ ⟨g, hgξ⟩, ?_⟩
  unfold span
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro z ⟨f, hf, rfl⟩
    rw [hg] at hf
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hf
    have haξ : (a : A.K) ∈ ξ := hBel.2.1 a.2
    have e : f = ⟨a, haξ⟩ * ⟨g, hgξ⟩ := by
      apply Subtype.ext
      rw [← ha]
      simp [Subalgebra.smul_def]
    have hmem : ρ ⟨a, haξ⟩ ∈ R' := hBel.2.2.1 (Subalgebra.mem_map.2 ⟨⟨a, haξ⟩, a.2, rfl⟩)
    rw [e, map_mul]
    have h := Submodule.smul_mem (Submodule.span R' {ρ ⟨g, hgξ⟩}) (⟨_, hmem⟩ : R')
      (Submodule.subset_span (Set.mem_singleton _))
    simpa [Subalgebra.smul_def] using h
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨⟨g, hgξ⟩, hgφ, rfl⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsResidueFrame
