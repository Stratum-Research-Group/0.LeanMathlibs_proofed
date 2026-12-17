import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageInResidueFieldProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PullbackAlongAsSpan
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PreimageSubalgebraBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.RadiusTorsorInBlowupModel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BlowupModelOfRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.HomogeneousChartOfNormalization
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageInResidueField
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

section
variable {Λ : Type u} [CommRing Λ] {L M : Type u} [Field L] [Algebra Λ L] [Field M] [Algebra Λ M]
  {ξ : Subalgebra Λ L} {ρ : ξ →ₐ[Λ] M} [FaithfulSMul Λ L] [FaithfulSMul Λ M]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageInResidueField.isCoherentIdeal_pullbackAlong (hb : ChartAxioms Λ) (hv : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hgr : GradingProperties Λ) (hnf : NormalizationFinite Λ) (hni : NormalizationInvariant Λ)
    (hker : ∀ x : ξ, ρ x = 0 ↔ ¬ IsUnitIn ξ (x : L)) (hsurj : Function.Surjective ρ) {X : PointSpace Λ L}
    (hX : IsNormalVariety X) (hξX : ξ ∈ X) {j : ℕ} {G : TorusGrading Λ L j} {G' : TorusGrading Λ M j} (hXinv : G.IsCoveredByHomogeneousCharts X)
    (heqv : ∀ l (x : ξ), (x : L) ∈ G.pc l → ρ x ∈ G'.pc l) {JJ : IdealSheaf Λ L} (hJ : IsCoherentIdeal X JJ)
    (hJinv : G.IsHomogeneousIdeal X JJ) (h1 : (1 : L) ∈ radicalIn ξ (JJ ξ)) :
    IsCoherentIdeal (normalizedClosure X ξ ρ) (pullbackAlong X ξ ρ JJ) ∧ G'.IsHomogeneousIdeal (normalizedClosure X ξ ρ) (pullbackAlong X ξ ρ JJ) := by
  have loc : ∀ R ∈ normalizedClosure X ξ ρ, ∃ B S', Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart B ∧ G'.IsHomogeneous B ∧ R ∈ spec B ∧
      IsGeneratedOn B (pullbackAlong X ξ ρ JJ) S' ∧ (∀ f ∈ S', IsHomogeneous G' f) ∧ ∃ f ∈ S', f ≠ 0 := by
    rintro R ⟨A₀, hA₀, hA₀X, hA₀ξ, hR⟩
    obtain ⟨A, hA, hAi, hAX, hAξ, hRA⟩ := exists_homogeneous_chart_mem_spec_normalization hb hv hnf hker hsurj hX hξX hXinv hA₀ hA₀X hA₀ξ hR
    obtain ⟨S, -, hSg, hSh, -, -⟩ := hI.inv_fin hJ hJinv hA hAi hAX
    obtain ⟨hB, hfr, hfg⟩ := isNormalAffineChart_normalization_imageInResidueField hb hv hnf hker hsurj hX hξX hA hAX hAξ
    have hBi : G'.IsHomogeneous (normalization (imageInResidueField ξ ρ A)) := hni (isHomogeneous_imageInResidueField hgr heqv hAξ hAi) hfg hfr
    have hSξ : S ⊆ ξ := fun s hs => hAξ (hSg.1 hs)
    refine ⟨_, {z | ∃ y : ξ, (y : L) ∈ S ∧ z = ρ y}, hB, hBi, hRA, ⟨?_, fun R'' h => ?_⟩, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact RadiusTorsor.le_normalization _ ⟨y, hSg.1 hy, rfl⟩
    · exact pullbackAlong_eq_spanIn_image hb hv hI hX hJ hker hAX hAξ hSg (hb.spec_iff.1 h).1
        ((RadiusTorsor.le_normalization _).trans (RadiusTorsor.le_of_mem_spec h))
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨l, hl⟩ := hSh _ hy
      exact ⟨l, heqv l y hl⟩
    · have hξA : ξ ∈ spec A := hv.chart_mem hX hAX hξX hAξ
      obtain ⟨-, n, hn⟩ := h1
      rw [one_pow, hSg.2 ξ hξA] at hn
      unfold spanIn at hn
      rw [Submodule.span_eq] at hn
      obtain ⟨s, hs, h, hne⟩ := exists_mem_apply_ne_zero_of_one_mem_spanIn hb hker hSξ (hb.spec_iff.1 hξA).1 hn
      exact ⟨_, ⟨⟨s, h⟩, hs, rfl⟩, hne⟩
  refine ⟨hI.loc (fun R hR => ?_), hI.inv_loc (fun R hR => ?_)⟩
  · obtain ⟨B, S', hB, -, hRB, hg, -, hne⟩ := loc R hR
    exact ⟨B, S', hB, hRB, hg, hne⟩
  · obtain ⟨B, S', hB, hBi, hRB, hg, hh, -⟩ := loc R hR
    exact ⟨B, S', hB, hBi, hRB, hg, hh⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageInResidueField
