import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SliceGeneralizationOfRegularLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ResidueOnImage
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ResidueOnImageSpanSingleton
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BoundaryIdealImageAsSpan
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BoundaryMonoidUnits
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PointPushforward
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SliceClosure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SliceSncGeneralization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SliceStrictNormalCrossingsOfSeparated
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.CompositeOfValuationSubalgebras
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ImagePointLocalRing end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ImagePointLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PointPushforward end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PointPushforward
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward

open scoped BigOperators
open IsLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ImagePointLocalRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PointPushforward Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward
universe u

section
variable {k K K' : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]
  [Field K'] [Algebra k K'] [FaithfulSMul k K']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.le_of_residue_mem_imageInResidueField {η : Subalgebra k K} (hη : IsValuationSubalgebra η) (ρ : η →ₐ[k] K')
    (hker : ∀ z : η, ρ z = 0 ↔ ¬ IsUnitIn η (z : K)) {W : PointSpace k K} (hW : IsNormalVariety W) {x R : Subalgebra k K}
    (hx : x ∈ W) (hR : R ∈ W) (hxη : x ≤ η) (hRη : R ≤ η)
    (hρ : ∀ y : η, (y : K) ∈ R → ρ y ∈ imageInResidueField η ρ x) : R ≤ x := by
  have hxpt := isChartPoint_of_mem hW hx
  have := MonomialDegreeIdeal.isLocalRing_of_isChartPoint hxpt
  have hxloc : IsLocalSubalgebra x := (NormalAffineChart.isLocalSubalgebra_and_isNormal_of_isChartPoint hxpt).1
  have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.isLocalRing_imageInResidueField η ρ hxη
  have hix : IsLocalSubalgebra (imageInResidueField η ρ x) := NormalAffineChart.isLocalSubalgebra_iff.2 this
  obtain ⟨O', hO', hO'd⟩ := NormalAffineChart.exists_isValuationSubalgebra_dominates k hix
  have hOv := isValuationSubalgebra_composite hη ρ hker hO'
  have hOloc : IsLocalSubalgebra (composite η ρ O') := (NormalAffineChart.isLocalSubalgebra_and_isNormal_of_isValuationSubalgebra k hOv).1
  have hRO : R ≤ composite η ρ O' := fun y hy => mem_composite.2 ⟨hRη hy, hO'd.1 (hρ ⟨y, hRη hy⟩ hy)⟩
  obtain ⟨R₁, ⟨hR₁s, hR₁d⟩, -⟩ := NormalAffineChart.existsUnique_mem_spec_dominates hOloc hRO
  have hxO : Dominates (composite η ρ O') x := by
    refine ⟨fun z hz => mem_composite.2 ⟨hxη hz, hO'd.1 ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward.mem_imageInResidueField η ρ).2 ⟨⟨z, hxη hz⟩, hz, rfl⟩)⟩, ?_⟩
    rintro z ⟨hz, hnu⟩
    refine ⟨mem_composite.2 ⟨hxη hz, hO'd.1 ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward.mem_imageInResidueField η ρ).2 ⟨⟨z, hxη hz⟩, hz, rfl⟩)⟩, ?_⟩
    intro hU
    obtain ⟨hzi, hzi'⟩ := mem_composite.1 hU.2.2
    have hzη : IsUnitIn η z := ⟨hxη hz, hU.2.1, hzi⟩
    have hnx : ρ ⟨z, hxη hz⟩ ∈ nonUnitsIn (imageInResidueField η ρ x) :=
      ⟨(Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward.mem_imageInResidueField η ρ).2 ⟨_, hz, rfl⟩, fun h => hnu ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward.isUnitIn_imageInResidueField_iff hker hxη (oneAddIsUnitOfNonUnit_of_isLocalSubalgebra hxloc) ⟨z, hxη hz⟩ hz).1 h)⟩
    have hnO := hO'd.2 hnx
    apply hnO.2
    refine ⟨hnO.1, ?_, ?_⟩
    · intro h0; exact ((hker ⟨z, hxη hz⟩).1 h0) hzη
    · rw [← apply_inv_of_isUnitIn ρ hzη]; exact hzi'
  obtain ⟨A, -, hRA, hAW⟩ := exists_isNormalAffineChart_mem_spec hW hR
  have hR₁W : R₁ ∈ W := hAW (NormalAffineChart.mem_spec_trans hRA hR₁s)
  have he := hW.2 R₁ hR₁W x hx _ hOv hR₁d hxO
  rw [← he]
  exact NormalAffineChart.le_of_mem_spec hR₁s

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice
