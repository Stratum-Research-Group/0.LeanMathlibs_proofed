import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartAndBlowupAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UnitRadiusQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogBlowupComposition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UnitBallConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BlowupModelOpenSubspace
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.SncLocusHomogeneous
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UnitBallAndPrincipalLocus
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.OpenLoci
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.sncPrincipalLocusIsOpenInvariant_of_sncLocusOpen (Λ : Type u) [CommRing Λ] [LogGeometryFoundations Λ]
    {nb : ℕ} {tb : Fin nb → Λ} (hSO : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.SncLocusOpen Λ tb) (hSI : JacobianCriterion.SncLocusIsHomogeneous Λ tb) : LogStepPreservation.SncPrincipalLocusIsOpenInvariant Λ tb := by
  intro K _ _ _ j F hsc hπ W Wm I J hWm hWWm hWinv hI hIinv hIco hJ hJinv
  by_cases hne : W.Nonempty
  · obtain ⟨M1, hM1, hYM⟩ := LogStepPreservation.exists_isBlowupModel_isOpenSubspace_normalizedBlowup (F := F) (ModelAxioms.normalizedBlowupProperties Λ) (ModelAxioms.modelProperties Λ) hWm hWWm hne hWinv
      ⟨hI, hIinv, hIco⟩
    have hWv := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isNormalVariety_of_isOpenSubspace (ModelAxioms.varietyProperties Λ) (ModelAxioms.modelProperties Λ) hWm hWWm hne
    have hYvar := (ModelAxioms.normalizedBlowupProperties Λ).var hWv.1 hI
    have hYinv : F.G.IsCoveredByHomogeneousCharts (normalizedBlowup W I) := hYvar.2.2.2 F.G hWinv hIinv
    have hYY : IsOpenSubspace (normalizedBlowup W I) (normalizedBlowup W I) := ⟨subset_rfl, fun _ hR => (ModelAxioms.varietyProperties Λ).pt hYvar.1 hR⟩
    have hpull := (ModelAxioms.idealSheafProperties Λ).pull_idl hWv.1 hYY (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.liesOver_normalizedBlowup W I) hJ
    have hJY : IsCoherentIdeal (normalizedBlowup W I) (pullback W J) := hpull.1
    have hJYinv : F.G.IsHomogeneousIdeal (normalizedBlowup W I) (pullback W J) := hpull.2.2 F.G hWinv hYinv hJinv
    have hPo : IsOpenSubspace {R ∈ normalizedBlowup W I | IsPrincipalAt (pullback W J) R} (normalizedBlowup W I) :=
      ((ModelAxioms.idealSheafProperties Λ).unit_open hYY hJY).2.1
    have hNinv := ((ModelAxioms.normalizedBlowupProperties Λ).var hYvar.1 hJY).2.2.2 F.G hYinv hJYinv
    have heqP : {R ∈ normalizedBlowup W I | IsPrincipalAt (pullback W J) R} = normalizedBlowup W I ∩ normalizedBlowup (normalizedBlowup W I) (pullback W J) := by
      ext R
      constructor
      · rintro ⟨hR, hP⟩
        exact ⟨hR, ((ModelAxioms.normalizedBlowupProperties Λ).of_princ hYvar.1 hJY hR).2 hP⟩
      · rintro ⟨hR, hN⟩
        exact ⟨hR, ((ModelAxioms.normalizedBlowupProperties Λ).of_princ hYvar.1 hJY hR).1 hN⟩
    have hPinv : F.G.IsCoveredByHomogeneousCharts {R ∈ normalizedBlowup W I | IsPrincipalAt (pullback W J) R} := by
      rw [heqP]; exact (ModelAxioms.intersectionInvariance Λ) K j F.G _ _ hYinv hNinv
    have hSo : IsOpenSubspace {R ∈ M1 | IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R} M1 := (hSO K j F hsc M1 hM1).2
    have hSinv : F.G.IsCoveredByHomogeneousCharts {R | R ∈ M1 ∧ IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R} := hSI K j F hsc hπ M1 hM1
    have heq : {R | R ∈ normalizedBlowup W I ∧ IsStrictNormalCrossingsPrincipal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) R ∧ IsPrincipalAt (pullback W J) R} =
        {R ∈ normalizedBlowup W I | IsPrincipalAt (pullback W J) R} ∩ {R | R ∈ M1 ∧ IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R} := by
      ext R
      constructor
      · rintro ⟨hR, hS, hP⟩
        exact ⟨⟨hR, hP⟩, hYM.1 hR, hS⟩
      · rintro ⟨⟨hR, hP⟩, -, hS⟩
        exact ⟨hR, hS, hP⟩
    rw [heq]
    exact ⟨(ModelAxioms.varietyProperties Λ).inter hPo hSo, (ModelAxioms.intersectionInvariance Λ) K j F.G _ _ hPinv hSinv⟩
  · have hno : ∀ R, R ∉ normalizedBlowup W I := by
      rintro R ⟨R0, hR0, -⟩
      exact hne ⟨R0, hR0⟩
    exact ⟨⟨fun R hR => hR.1, fun R hR => (hno R hR.1).elim⟩, fun R hR => (hno R hR.1).elim⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
