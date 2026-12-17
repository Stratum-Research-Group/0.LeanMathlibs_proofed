import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.RadiusTorsorInBlowupModel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BlowupModelOfRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PreimageSubalgebraBound
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.PullbackAlongDomination
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageInResidueField
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

section
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} {L M : Type u} [Field L] [Algebra Λ L] [Field M] [Algebra Λ M]
  {ξ : Subalgebra Λ L} {ρ : ξ →ₐ[Λ] M}

variable [FaithfulSMul Λ L]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageInResidueField.pullbackAlong_eq_spanIn_image (hb : ChartAxioms Λ) (hv : VarietyProperties Λ) (hI : IdealSheafProperties Λ) {X : PointSpace Λ L} (hX : IsNormalVariety X) {JJ : IdealSheaf Λ L}
    (hJ : IsCoherentIdeal X JJ) (hker : ∀ x : ξ, ρ x = 0 ↔ ¬ IsUnitIn ξ (x : L)) {A : Subalgebra Λ L} (hAX : spec A ⊆ X)
    (hAξ : A ≤ ξ) {S : Set L} (hS : IsGeneratedOn A JJ S) {R : Subalgebra Λ M} (hRl : IsLocalSubalgebra R)
    (hAR : imageInResidueField ξ ρ A ≤ R) :
    pullbackAlong X ξ ρ JJ R = spanIn R {z | ∃ y : ξ, (y : L) ∈ S ∧ z = ρ y} := by
  have hQl := isLocalRing_comap hker hRl
  have hAQ := le_preimageSubalgebra_of_imageInResidueField_le hAξ hAR
  obtain ⟨R₁, ⟨hR₁A, hd₁⟩, -⟩ := hb.centre hQl hAQ
  have hR₁X := hAX hR₁A
  have hR₁Q : R₁ ≤ preimageSubalgebra ρ R := hd₁.1
  have hSξ : S ⊆ ξ := fun s hs => hAξ (hS.1 hs)
  apply Set.Subset.antisymm
  · intro z hz
    refine (Submodule.span_le.2 ?_) hz
    rintro _ ⟨x, RY, hRY, hRYξ, hxJ, hρ, rfl⟩
    have hRYQ : RY ≤ preimageSubalgebra ρ R := fun y hy => mem_comap.2 ⟨hRYξ hy, hρ ⟨y, hRYξ hy⟩ hy⟩
    obtain ⟨AY, -, hRYs, hAYX⟩ := hv.pt hX hRY
    obtain ⟨R₂, ⟨hR₂s, hd₂⟩, -⟩ := hb.centre hQl ((RadiusTorsor.le_of_mem_spec hRYs).trans hRYQ)
    have h12 : R₁ = R₂ := hv.dom_eq hX hR₁X (hAYX hR₂s) hQl hd₁ hd₂
    have hRY1 : RY ≤ R₁ := h12 ▸ le_center_of_dominates hRYs hR₂s hRYQ hd₂
    have hx1 : (x : L) ∈ JJ R₁ := by
      rw [hI.gen hX hJ hRY hR₁X hRY1]
      exact Submodule.subset_span hxJ
    rw [hS.2 R₁ hR₁A] at hx1
    obtain ⟨_, hm⟩ := map_mem_spanIn_image_of_mem_spanIn hR₁Q hSξ hx1
    exact hm
  · intro z hz
    refine (Submodule.span_le.2 ?_) hz
    rintro _ ⟨y, hy, rfl⟩
    refine Submodule.subset_span ⟨y, R₁, hR₁X, hR₁Q.trans comap_le, ?_, fun w hw => ?_, rfl⟩
    · rw [hS.2 R₁ hR₁A]
      exact Submodule.subset_span hy
    · obtain ⟨_, h⟩ := mem_comap.1 (hR₁Q hw)
      exact h

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImageInResidueField
