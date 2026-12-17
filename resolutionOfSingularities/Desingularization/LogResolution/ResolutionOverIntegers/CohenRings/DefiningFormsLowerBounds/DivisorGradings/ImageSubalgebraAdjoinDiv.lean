import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BoundaryVarietyDefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.NormalizedStrictTransformOpen
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NormSphereTopologyOfFiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ResidueMapImageSpan
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DominationAndImageLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageIdealLiftTopology
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PointOverUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.AmbientQuasiProjectivity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.InitialModel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.InitialPointsOverTube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.InitialVarietyAndBlowupFrame
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GenericLocalRingUnits
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.NormalizationOfImageSubalgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizationImage end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizationImage
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImagePoints end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImagePoints

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.StrictTransform
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizationImage
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms   Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImagePoints
universe u

variable {Λ : Type u} [CommRing Λ] [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.HasBaseDatum Λ]
variable {K KY : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field KY] [Algebra Λ KY] [FaithfulSMul Λ KY]
  {F : EquivariantBoundaryVariety Λ K 0} {FY : EquivariantBoundaryVariety Λ KY 0}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.StrictTransform.residueMap_ne_zero (e : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ClosedEmbedding F FY) {x : e.η} (hu : IsUnitIn e.η (x : KY)) : e.ρ x ≠ 0 :=
  fun h => (e.ker x).1 h hu

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.StrictTransform.residueMap_div (e : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ClosedEmbedding F FY) (x j : e.η) (hj : IsUnitIn e.η (j : KY)) (h : (x : KY) / j ∈ e.η) :
    e.ρ ⟨(x : KY) / j, h⟩ = e.ρ x / e.ρ j := by
  have h1 : (⟨(x : KY) / j, h⟩ : e.η) * j = x := Subtype.ext (by simp [div_mul_cancel₀ _ hj.2.1])
  have h2 := congrArg e.ρ h1
  rw [map_mul] at h2
  exact eq_div_of_mul_eq (residueMap_ne_zero e hj) h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.StrictTransform.isUnitIn_residueMap_of_liftSubalgebra (e : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ClosedEmbedding F FY) {S : Subalgebra Λ K} {x : e.η} (h : IsUnitIn (liftSubalgebra e S) (x : KY)) :
    IsUnitIn S (e.ρ x) := by
  have hi : (x : KY)⁻¹ ∈ e.η := liftSubalgebra_le_genericLocalRing e S h.2.2
  have hu : IsUnitIn e.η (x : KY) := ⟨x.2, h.2.1, hi⟩
  refine ⟨residueMap_mem_of_mem_liftSubalgebra e h.1, residueMap_ne_zero e hu, ?_⟩
  rw [← residueMap_inv e hu]
  exact residueMap_mem_of_mem_liftSubalgebra e (x := ⟨_, hi⟩) h.2.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.StrictTransform.adjoin_div_le_imageSubalgebra (e : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ClosedEmbedding F FY) {J : IdealSheaf Λ KY} {R0 R1 : Subalgebra Λ KY} (hR0 : R0 ∈ FY.X)
    (hle0 : R0 ≤ e.η) (hR01 : R0 ≤ R1) (hR1 : R1 ≤ e.η) (j0 : e.η) (hu : IsUnitIn e.η (j0 : KY))
    (hdiv : ∀ f ∈ J R0, f / (j0 : KY) ∈ R1) :
    Algebra.adjoin Λ ((imageSubalgebra e R0 : Set K) ∪ (fun f => f / e.ρ j0) '' imageIdeal e J (imageSubalgebra e R0)) ≤ imageSubalgebra e R1 := by
  rw [Algebra.adjoin_le_iff]
  rintro y (hy | ⟨g, hg, rfl⟩)
  · obtain ⟨x, hx, rfl⟩ := (mem_imageSubalgebra e).1 hy
    exact residueMap_mem_imageSubalgebra e x (hR01 hx)
  · obtain ⟨x, hx, rfl⟩ := (mem_imageIdeal_imageSubalgebra_iff e hR0 hle0).1 hg
    have hq := hdiv _ hx
    show e.ρ x / e.ρ j0 ∈ imageSubalgebra e R1
    rw [← residueMap_div e x j0 hu (hR1 hq)]
    exact residueMap_mem_imageSubalgebra e _ hq

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.StrictTransform.imageSubalgebra_adjoin_div_le (e : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ClosedEmbedding F FY) {J : IdealSheaf Λ KY} (hJ : IsCoherentIdeal FY.X J) {R0 : Subalgebra Λ KY} (hR0 : R0 ∈ FY.X)
    (hle0 : R0 ≤ e.η) (j0 : e.η) (hu : IsUnitIn e.η (j0 : KY))
    (hB0 : Algebra.adjoin Λ ((R0 : Set KY) ∪ (fun f => f / (j0 : KY)) '' J R0) ≤ e.η) :
    imageSubalgebra e (Algebra.adjoin Λ ((R0 : Set KY) ∪ (fun f => f / (j0 : KY)) '' J R0)) ≤
      Algebra.adjoin Λ ((imageSubalgebra e R0 : Set K) ∪ (fun f => f / e.ρ j0) '' imageIdeal e J (imageSubalgebra e R0)) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (mem_imageSubalgebra e).1 hy
  suffices H : ∀ z (hz : z ∈ Algebra.adjoin Λ ((R0 : Set KY) ∪ (fun f => f / (j0 : KY)) '' J R0)) (h : z ∈ e.η),
      e.ρ ⟨z, h⟩ ∈ Algebra.adjoin Λ ((imageSubalgebra e R0 : Set K) ∪ (fun f => f / e.ρ j0) '' imageIdeal e J (imageSubalgebra e R0)) from
    H _ hx x.2
  intro z hz
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    intro h
    rcases hz with hz | ⟨f, hf, rfl⟩
    · exact Algebra.subset_adjoin (Or.inl (residueMap_mem_imageSubalgebra e ⟨z, h⟩ hz))
    · have hfη : f ∈ e.η := hle0 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms.subset_of_isCoherentIdeal FY.var hJ hR0 hf)
      apply Algebra.subset_adjoin
      right
      refine ⟨e.ρ ⟨f, hfη⟩, (mem_imageIdeal_imageSubalgebra_iff e hR0 hle0).2 ⟨⟨f, hfη⟩, hf, rfl⟩, ?_⟩
      exact (residueMap_div e ⟨f, hfη⟩ j0 hu h).symm
  | algebraMap r =>
    intro h
    have hr : (⟨algebraMap Λ KY r, h⟩ : e.η) = algebraMap Λ e.η r := rfl
    rw [hr, AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ r
  | add a b ha hb iha ihb =>
    intro h
    have hab : (⟨a + b, h⟩ : e.η) = ⟨a, hB0 ha⟩ + ⟨b, hB0 hb⟩ := rfl
    rw [hab, map_add]
    exact add_mem (iha _) (ihb _)
  | mul a b ha hb iha ihb =>
    intro h
    have hab : (⟨a * b, h⟩ : e.η) = ⟨a, hB0 ha⟩ * ⟨b, hB0 hb⟩ := rfl
    rw [hab, map_mul]
    exact mul_mem (iha _) (ihb _)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.StrictTransform
