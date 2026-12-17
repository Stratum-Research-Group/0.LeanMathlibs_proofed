import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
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
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageIdealCoherence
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

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.StrictTransform.exists_dominated_mem_normalizedBlowup_imageIdeal (e : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ClosedEmbedding F FY) {J : IdealSheaf Λ KY} (hJ : FY.IsAdmissibleIdeal FY.X J) {V : PointSpace Λ KY}
    (hV : IsOpenSubspace V (normalizedBlowup FY.X J)) (hηV : e.η ∈ V) {A : Subalgebra Λ KY} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hAV : spec A ⊆ V)
    (hAη : A ≤ e.η) {S : Subalgebra Λ K} (hS : S ∈ spec (normalization (imageSubalgebra e A))) :
    ∃ R1 ∈ V, R1 ≤ e.η ∧ imageSubalgebra e R1 ≤ S ∧ ∃ R0 ∈ FY.X, R0 ≤ e.η ∧ Dominates R1 R0 ∧
      S ∈ normalizedBlowup F.X (imageIdeal e J) ∧ Dominates S (imageSubalgebra e R0) := by
  have hW : IsNormalVariety (normalizedBlowup FY.X J) := ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.normalizedBlowupProperties Λ).var FY.var hJ.1).1
  have hηA : e.η ∈ spec A := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.varietyProperties Λ).chart_mem hW (hAV.trans hV.1) (hV.1 hηV) hAη
  have hNc : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (normalization (imageSubalgebra e A)) := ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.normalizationFinite Λ) (image_fg e hA.1 hAη) (isFractionField_imageSubalgebra e hηA)).1
  have hSn : IsNormal S := (NormalAffineChart.isLocalSubalgebra_and_isNormal_of_isChartPoint ⟨_, hNc, hS⟩).2.1
  have hSloc : IsLocalSubalgebra S := (NormalAffineChart.mem_spec_iff.1 hS).1
  have hNS : normalization (imageSubalgebra e A) ≤ S := NormalAffineChart.le_of_mem_spec hS
  have hAT : A ≤ liftSubalgebra e S := fun z hz =>
    (mem_liftSubalgebra e).2 ⟨⟨z, hAη hz⟩, hNS (le_normalization _ (residueMap_mem_imageSubalgebra e ⟨z, hAη hz⟩ hz)), rfl⟩
  obtain ⟨R1, ⟨hR1A, hdomT⟩, -⟩ := NormalAffineChart.existsUnique_mem_spec_dominates (isLocalSubalgebra_liftSubalgebra e hSloc) hAT
  have hR1V := hAV hR1A
  have hR1η : R1 ≤ e.η := hdomT.1.trans (liftSubalgebra_le_genericLocalRing e S)
  have himg1 : imageSubalgebra e R1 ≤ S := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (mem_imageSubalgebra e).1 hy
    exact residueMap_mem_of_mem_liftSubalgebra e (hdomT.1 hx)
  have hnonU : ∀ x : e.η, (x : KY) ∈ nonUnitsIn R1 → e.ρ x ∈ nonUnitsIn S := by
    intro x hx
    obtain ⟨hxT, hnu⟩ := hdomT.2 hx
    exact ⟨residueMap_mem_of_mem_liftSubalgebra e hxT, fun hU => hnu (isUnitIn_liftSubalgebra e hU)⟩
  have hunit : ∀ x : e.η, IsUnitIn R1 (x : KY) → IsUnitIn S (e.ρ x) := fun x hx => isUnitIn_residueMap_of_liftSubalgebra e (NormalAffineChart.IsUnitIn.mono hdomT.1 hx)
  obtain ⟨R0, hR0, j0, hj0, hj0ne, B0, hB0, hR1B, hdom10⟩ := hV.1 hR1V
  subst hB0
  have hle0 : R0 ≤ e.η := hdom10.1.trans hR1η
  have hB0R1 : Algebra.adjoin Λ ((R0 : Set KY) ∪ (fun f => f / j0) '' J R0) ≤ R1 :=
    (le_normalization _).trans (NormalAffineChart.le_of_mem_spec hR1B)
  have hdiv : ∀ f ∈ J R0, f / j0 ∈ R1 := fun f hf => hB0R1 (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩))
  have hu : IsUnitIn e.η j0 := isUnitIn_genericLocalRing_of_dvd e hJ hR0 hle0 hj0 hj0ne (fun f hf => hR1η (hdiv f hf))
  let j0' : e.η := ⟨j0, hu.1⟩
  have hRX : imageSubalgebra e R0 ∈ F.X := (e.pts _).2 ⟨R0, hR0, hle0, rfl⟩
  have hj : e.ρ j0' ∈ imageIdeal e J (imageSubalgebra e R0) := (mem_imageIdeal_imageSubalgebra_iff e hR0 hle0).2 ⟨j0', hj0, rfl⟩
  have hBxS := (adjoin_div_le_imageSubalgebra (J := J) e hR0 hle0 hdom10.1 hR1η j0' hu hdiv).trans himg1
  obtain ⟨R', ⟨hR'sp, hdomS⟩, -⟩ := NormalAffineChart.existsUnique_mem_spec_dominates hSloc (normalization_le_of_integrallyClosed hBxS hSn)
  have hR0B : imageSubalgebra e R0 ≤ Algebra.adjoin Λ ((imageSubalgebra e R0 : Set K) ∪ (fun f => f / e.ρ j0') '' imageIdeal e J (imageSubalgebra e R0)) :=
    fun y hy => Algebra.subset_adjoin (Or.inl hy)
  have hR'le : imageSubalgebra e R0 ≤ R' := hR0B.trans ((le_normalization _).trans (NormalAffineChart.le_of_mem_spec hR'sp))
  have hdomR : Dominates R' (imageSubalgebra e R0) := by
    refine ⟨hR'le, fun y hy => ?_⟩
    obtain ⟨hyR, hnu⟩ := hy
    obtain ⟨x, hx, rfl⟩ := (mem_imageSubalgebra e).1 hyR
    have h0 : (x : KY) ∈ nonUnitsIn R0 :=
      ⟨hx, fun hu0 => hnu ((isUnitIn_imageSubalgebra_iff e hle0 (isLocalSubalgebra_of_mem FY.var hR0) x hx).2 hu0)⟩
    have h1 := hnonU x (hdom10.2 h0)
    exact ⟨hR'le hyR, fun hU => h1.2 (NormalAffineChart.IsUnitIn.mono hdomS.1 hU)⟩
  have hR'nbl : R' ∈ normalizedBlowup F.X (imageIdeal e J) := ⟨imageSubalgebra e R0, hRX, e.ρ j0', hj, residueMap_ne_zero e hu, _, rfl, hR'sp, hdomR⟩
  obtain ⟨C', hC', hR'C', -⟩ := exists_isNormalAffineChart_of_mem ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.normalizedBlowupProperties Λ).var F.var (isCoherentIdeal_imageIdeal e hJ)).1 hR'nbl
  have hR'n : IsNormal R' := (NormalAffineChart.isLocalSubalgebra_and_isNormal_of_isChartPoint ⟨C', hC', hR'C'⟩).2.1
  have hρN : ∀ x : e.η, (x : KY) ∈ normalization (Algebra.adjoin Λ ((R0 : Set KY) ∪ (fun f => f / j0) '' J R0)) →
      e.ρ x ∈ R' := by
    intro x hx
    have h1 := imageSubalgebra_normalization_le e (hB0R1.trans hR1η) (residueMap_mem_imageSubalgebra e x hx)
    have h2 := normalization_mono (imageSubalgebra_adjoin_div_le e hJ.1 hR0 hle0 j0' hu (hB0R1.trans hR1η)) h1
    exact NormalAffineChart.le_of_mem_spec hR'sp h2
  have hunit' : ∀ y ∈ R', IsUnitIn S y → IsUnitIn R' y := by
    intro y hy hU
    by_contra hn
    exact (hdomS.2 ⟨hy, hn⟩).2 hU
  have hAR' : imageSubalgebra e A ≤ R' := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := (mem_imageSubalgebra e).1 hy
    obtain ⟨c, hc, d, hd, hud, had⟩ := (NormalAffineChart.mem_spec_iff.1 hR1B).2.2 _ (NormalAffineChart.le_of_mem_spec hR1A ha)
    have hcη : c ∈ e.η := hR1η (NormalAffineChart.le_of_mem_spec hR1B hc)
    have hdη : d ∈ e.η := hR1η (NormalAffineChart.le_of_mem_spec hR1B hd)
    have hudη : IsUnitIn e.η (⟨d, hdη⟩ : e.η) := NormalAffineChart.IsUnitIn.mono hR1η hud
    have hρd : IsUnitIn R' (e.ρ ⟨d, hdη⟩) :=
      hunit' _ (hρN ⟨d, hdη⟩ hd) (hunit ⟨d, hdη⟩ hud)
    have hq : (a : e.η) = ⟨(⟨c, hcη⟩ : e.η) / (⟨d, hdη⟩ : e.η), by simpa [← had] using a.2⟩ :=
      Subtype.ext (by simpa using had)
    rw [hq, residueMap_div e ⟨c, hcη⟩ ⟨d, hdη⟩ hudη, div_eq_mul_inv]
    exact mul_mem (hρN ⟨c, hcη⟩ hc) hρd.2.2
  have hNR' : normalization (imageSubalgebra e A) ≤ R' := normalization_le_of_integrallyClosed hAR' hR'n
  have hSR' : S ≤ R' := by
    intro z hz
    obtain ⟨a, ha, b, hb, hub, rfl⟩ := (NormalAffineChart.mem_spec_iff.1 hS).2.2 z hz
    have hbu := hunit' b (hNR' hb) hub
    rw [div_eq_mul_inv]
    exact mul_mem (hNR' ha) hbu.2.2
  have hSeq : S = R' := le_antisymm hSR' hdomS.1
  subst hSeq
  exact ⟨R1, hR1V, hR1η, himg1, R0, hR0, hle0, hdom10, hR'nbl, hdomR⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.StrictTransform
