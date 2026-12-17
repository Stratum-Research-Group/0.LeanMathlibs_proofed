import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageIdealCoherence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageSubalgebraAdjoinDiv
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GenericLocalRingUnits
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
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DominatedPointInNormalizedBlowup
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizationImage end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizationImage
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImagePoints end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImagePoints
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.StrictTransform end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.StrictTransform

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.StrictTransform
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizationImage
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms   Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImagePoints
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.StrictTransform.spanIn_spanIn_of_le {k L : Type u} [CommRing k] [Field L] [Algebra k L] {R S : Subalgebra k L} (h : R ≤ S)
    (T : Set L) : spanIn S (spanIn R T) = spanIn S T := by
  apply Set.Subset.antisymm
  · intro x hx
    change x ∈ Submodule.span S (spanIn R T) at hx
    change x ∈ Submodule.span S T
    refine (Submodule.span_le.2 ?_) hx
    intro y hy
    change y ∈ Submodule.span R T at hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul r a _ ha =>
      have : r • a = (⟨r, h r.2⟩ : S) • a := rfl
      rw [SetLike.mem_coe, this]; exact Submodule.smul_mem _ _ ha
  · intro x hx
    change x ∈ Submodule.span S T at hx
    change x ∈ Submodule.span S (spanIn R T)
    exact (Submodule.span_mono (fun y hy => Submodule.subset_span hy)) hx

variable {Λ : Type u} [CommRing Λ] [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.HasBaseDatum Λ]
variable {K KY : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field KY] [Algebra Λ KY] [FaithfulSMul Λ KY]
  {F : EquivariantBoundaryVariety Λ K 0} {FY : EquivariantBoundaryVariety Λ KY 0}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.StrictTransform.isNormalAffineChart_normalization_imageSubalgebra (e : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ClosedEmbedding F FY) {J : IdealSheaf Λ KY} (hJ : FY.IsAdmissibleIdeal FY.X J) {V : PointSpace Λ KY}
    (hV : IsOpenSubspace V (normalizedBlowup FY.X J)) (hηV : e.η ∈ V) {A : Subalgebra Λ KY} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A)
    (hAV : spec A ⊆ V) (hAη : A ≤ e.η) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (normalization (imageSubalgebra e A)) := by
  have hW : IsNormalVariety (normalizedBlowup FY.X J) := ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.normalizedBlowupProperties Λ).var FY.var hJ.1).1
  have hηA : e.η ∈ spec A := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.varietyProperties Λ).chart_mem hW (hAV.trans hV.1) (hV.1 hηV) hAη
  exact ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.normalizationFinite Λ) (image_fg e hA.1 hAη) (isFractionField_imageSubalgebra e hηA)).1

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.StrictTransform

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms   Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImagePoints Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizationImage Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.StrictTransform
universe u

variable (Λ : Type u) [CommRing Λ] [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.HasBaseDatum Λ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.normalizedStrictTransformIsOpen : NormalizedStrictTransformIsOpen.{u} Λ := by
  intro K KY _ _ _ _ _ _ F FY e J V hJ hV hηV
  have hJX := isCoherentIdeal_imageIdeal e hJ
  refine ⟨imageIdeal e J, ⟨hJX, SubalgebraTransport.idealSheaf_inv_of_grading_zero _ hJX, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro R hR
    rw [(Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.idealSheafProperties Λ).pull_self F.var F.idl hR]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hFrobeniusLiftBase⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.HasBaseDatum.ex (Λ := Λ)
    exact cosupportedIn_imageIdeal hFrobeniusLiftBase e hJ.1 (isCosupportedIn_of_isAdmissibleIdeal hJ) R hR
  · rintro S ⟨A, hA, hAV, hAη, hS⟩
    obtain ⟨-, -, -, -, -, -, -, -, hSn, -⟩ := exists_dominated_mem_normalizedBlowup_imageIdeal e hJ hV hηV hA hAV hAη hS
    exact hSn
  · rintro S ⟨A, hA, hAV, hAη, hS⟩
    exact ⟨_, isNormalAffineChart_normalization_imageSubalgebra e hJ hV hηV hA hAV hAη, hS, fun S' hS' => ⟨A, hA, hAV, hAη, hS'⟩⟩
  · rintro S ⟨A, hA, hAV, hAη, hS⟩
    obtain ⟨R1, hR1V, hR1η, himg1, R0, hR0, hle0, hdom10, -, hdomS⟩ := exists_dominated_mem_normalizedBlowup_imageIdeal e hJ hV hηV hA hAV hAη hS
    refine ⟨R1, hR1V, hR1η, himg1, ?_⟩
    have hSloc : IsLocalSubalgebra S := (NormalAffineChart.mem_spec_iff.1 hS).1
    have hR1loc : IsLocalSubalgebra R1 := isLocalSubalgebra_of_mem ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.normalizedBlowupProperties Λ).var FY.var hJ.1).1 (hV.1 hR1V)
    have hRX : imageSubalgebra e R0 ∈ F.X := (e.pts _).2 ⟨R0, hR0, hle0, rfl⟩
    have hπ : F.π (imageSubalgebra e R0) = e.ρ '' {x : e.η | (x : KY) ∈ FY.π R0} := e.π_eq R0 hR0 hle0
    rw [(Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.idealSheafProperties Λ).pull_at F.var hRX hSloc hdomS, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.idealSheafProperties Λ).pull_at FY.var hR0 hR1loc hdom10, hπ]
    have hP : FY.π R0 ⊆ R1 := fun x hx => hdom10.1 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms.subset_of_isCoherentIdeal FY.var FY.idl hR0 hx)
    have h1 := residueMap_image_spanIn e hR1η hP
    change spanIn S {g | ∃ x : e.η, (x : KY) ∈ FY.π R0 ∧ e.ρ x = g} =
      spanIn S {g | ∃ x : e.η, (x : KY) ∈ spanIn R1 (FY.π R0) ∧ e.ρ x = g}
    rw [h1, spanIn_spanIn_of_le himg1]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
