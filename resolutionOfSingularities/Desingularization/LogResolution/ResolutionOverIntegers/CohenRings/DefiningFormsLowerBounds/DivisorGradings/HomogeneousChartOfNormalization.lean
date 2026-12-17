import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PullbackAlongAsSpan
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PreimageSubalgebraBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.RadiusTorsorInBlowupModel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BlowupModelOfRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageInResidueFieldProperties
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.HomogeneousChartOfNormalization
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
  {ξ : Subalgebra Λ L} {ρ : ξ →ₐ[Λ] M}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageInResidueField.imageInResidueField_mono {A B : Subalgebra Λ L} (h : A ≤ B) : imageInResidueField ξ ρ A ≤ imageInResidueField ξ ρ B := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, h hx, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageInResidueField.imageInResidueField_le_of_le_preimageSubalgebra {A : Subalgebra Λ L} {R : Subalgebra Λ M} (h : A ≤ preimageSubalgebra ρ R) : imageInResidueField ξ ρ A ≤ R := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨_, h'⟩ := mem_comap.1 (h hy)
  exact h'

variable [FaithfulSMul Λ L]

variable [FaithfulSMul Λ M]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageInResidueField.exists_homogeneous_chart_mem_spec_normalization (hb : ChartAxioms Λ) (hv : VarietyProperties Λ) (hnf : NormalizationFinite Λ) (hker : ∀ x : ξ, ρ x = 0 ↔ ¬ IsUnitIn ξ (x : L))
    (hsurj : Function.Surjective ρ) {X : PointSpace Λ L} (hX : IsNormalVariety X) (hξX : ξ ∈ X) {j : ℕ}
    {G : TorusGrading Λ L j} (hXinv : G.IsCoveredByHomogeneousCharts X) {A₀ : Subalgebra Λ L} (hA₀ : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A₀)
    (hA₀X : spec A₀ ⊆ X) (hA₀ξ : A₀ ≤ ξ) {R : Subalgebra Λ M} (hR : R ∈ spec (normalization (imageInResidueField ξ ρ A₀))) :
    ∃ A, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ G.IsHomogeneous A ∧ spec A ⊆ X ∧ A ≤ ξ ∧ R ∈ spec (normalization (imageInResidueField ξ ρ A)) := by
  have hD₀ := (isNormalAffineChart_normalization_imageInResidueField hb hv hnf hker hsurj hX hξX hA₀ hA₀X hA₀ξ).1
  have hRn : IsNormal R := (hb.pt ⟨_, hD₀, hR⟩).2.1
  have hRl : IsLocalSubalgebra R := (hb.spec_iff.1 hR).1
  have hRle : normalization (imageInResidueField ξ ρ A₀) ≤ R := RadiusTorsor.le_of_mem_spec hR
  have hQl := isLocalRing_comap hker hRl
  have hA₀Q : A₀ ≤ preimageSubalgebra ρ R := le_preimageSubalgebra_of_imageInResidueField_le hA₀ξ ((RadiusTorsor.le_normalization _).trans hRle)
  obtain ⟨R₁, ⟨hR₁s, hd₁⟩, -⟩ := hb.centre hQl hA₀Q
  have hR₁X := hA₀X hR₁s
  obtain ⟨A, hA, hAi, hR₁A, hAX⟩ := hXinv R₁ hR₁X
  have hAR₁ : A ≤ R₁ := RadiusTorsor.le_of_mem_spec hR₁A
  have hR₁Q : R₁ ≤ preimageSubalgebra ρ R := hd₁.1
  have hAξ : A ≤ ξ := hAR₁.trans (hR₁Q.trans comap_le)
  obtain ⟨f, -, g, hgA, -, hgU, heq⟩ := hb.refine hA₀ hA hR₁s hR₁A
  have hCR₁ : away A g ≤ R₁ := Algebra.adjoin_le (by
    rintro x (hx | hx)
    · exact hAR₁ hx
    · rw [Set.mem_singleton_iff.1 hx]
      exact hgU.2.2)
  have hDc := (isNormalAffineChart_normalization_imageInResidueField hb hv hnf hker hsurj hX hξX hA hAX hAξ).1
  have hA₀C : A₀ ≤ away A g := by
    rw [← heq]
    exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hD₀C : normalization (imageInResidueField ξ ρ A₀) ≤ normalization (imageInResidueField ξ ρ (away A g)) :=
    RadiusTorsor.normalization_mono (imageInResidueField_mono hA₀C)
  have hCR : normalization (imageInResidueField ξ ρ (away A g)) ≤ R :=
    RadiusTorsor.normalization_le_of_le (imageInResidueField_le_of_le_preimageSubalgebra (hCR₁.trans hR₁Q)) hRn
  have hRC : R ∈ spec (normalization (imageInResidueField ξ ρ (away A g))) := hb.mid hR hD₀C hCR
  have hgξ : g ∈ ξ := hAξ hgA
  have hg0 : g ≠ 0 := hgU.2.1
  have hgUξ : IsUnitIn ξ g := ⟨hgξ, hg0, (hR₁Q.trans comap_le) hgU.2.2⟩
  have hg'D : ρ ⟨g, hgξ⟩ ∈ normalization (imageInResidueField ξ ρ A) := RadiusTorsor.le_normalization _ (map_mem_imageInResidueField hAξ hgA)
  have hg'0 : ρ ⟨g, hgξ⟩ ≠ 0 := fun h => (hker _).1 h hgUξ
  obtain ⟨hAw, hspec⟩ := hb.away_chart hDc hg'D hg'0
  have hCw : normalization (imageInResidueField ξ ρ (away A g)) ≤ away (normalization (imageInResidueField ξ ρ A)) (ρ ⟨g, hgξ⟩) := by
    refine RadiusTorsor.normalization_le_of_le ?_ hAw.2.2
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨n, hn⟩ := (hb.mem_away hgA hg0).1 hy
    refine (hb.mem_away hg'D hg'0).2 ⟨n, ?_⟩
    have he : ρ ⟨g, hgξ⟩ ^ n * ρ y = ρ ⟨g ^ n * y, hAξ hn⟩ := by
      rw [← map_pow, ← map_mul]
      rfl
    show ρ ⟨g, hgξ⟩ ^ n * ρ y ∈ _
    rw [he]
    exact RadiusTorsor.le_normalization _ (map_mem_imageInResidueField hAξ hn)
  have hwR : away (normalization (imageInResidueField ξ ρ A)) (ρ ⟨g, hgξ⟩) ≤ R := by
    apply Algebra.adjoin_le
    rintro x (hx | hx)
    · exact RadiusTorsor.normalization_le_of_le (imageInResidueField_le_of_le_preimageSubalgebra (hAR₁.trans hR₁Q)) hRn hx
    · rw [Set.mem_singleton_iff.1 hx]
      obtain ⟨hi, hρi⟩ := exists_inv_mem_and_map_inv_of_ne_zero hker hg'0
      obtain ⟨_, h'⟩ := mem_comap.1 (hR₁Q hgU.2.2)
      rw [← hρi]
      exact h'
  have hRw : R ∈ spec (away (normalization (imageInResidueField ξ ρ A)) (ρ ⟨g, hgξ⟩)) := hb.mid hRC hCw hwR
  rw [hspec] at hRw
  exact ⟨A, hA, hAi, hAX, hAξ, hRw.1⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageInResidueField
