import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.TiltChartLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ResidueImageIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ResiduePreimage Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapLift

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem idealNorm_congr {k L : Type u} [CommRing k] [Field L] [Algebra k L] (W : PointSpace k L) {J₁ J₂ : IdealSheaf k L}
    (h : ∀ R ∈ W, J₁ R = J₂ R) (w : LocalSeminorm k L) : idealNorm W J₁ w = idealNorm W J₂ w := by
  unfold idealNorm; congr 1; ext t; constructor
  · rintro ⟨R, hR, hc, f, hf, rfl⟩; exact ⟨R, hR, hc, f, by rwa [← h R hR], rfl⟩
  · rintro ⟨R, hR, hc, f, hf, rfl⟩; exact ⟨R, hR, hc, f, by rwa [h R hR], rfl⟩

theorem existsPointOverResidue_of_residueImageIntegrallyClosedOffBoundary (hN : ResidueImageIntegrallyClosedOffBoundary.{u} p) : ExistsPointOverResidue.{u} p := by
  intro K _ _ _ F hF m D hD _ W hW O hOD KH _ _ _ ρ hρ FH hFH w' hw'
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.idealSheafAxioms p
  have hPt := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.valuativePointProperties p
  obtain ⟨hWv, -, hMod, -, htube, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.blowupModelProperties p).var hW
  have hOv : IsValuationSubalgebra O := ((hD.1 0).2 O hOD).2.1.1
  obtain ⟨⟨hwX, hw1, S0, hS0, hc0⟩, hwn⟩ := hw'
  obtain ⟨Rw, hRwW, hRwX, hRw1, hRwO, hres⟩ := exists_residueSubalgebra_eq_of_one_mem_boundaryIdeal hN F hF D hD hW hOD hρ hFH hwX hw1
  have hlw := isLocalSubalgebra_of_mem hWv hRwW
  have hS0' : S0 ∈ normalizedClosure W O ρ := by rw [← hFH.1]; exact hS0
  obtain ⟨chart, -, hA0W, hA0O, Q0, hQ0, hSe⟩ := hS0'
  have hAB : residueSubalgebra O ρ chart ≤ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (residueSubalgebra O ρ chart) := fun x hx =>
    Algebra.subset_adjoin (isIntegral_algebraMap (R := ↥(residueSubalgebra O ρ chart)) (A := KH) (x := ⟨x, hx⟩))
  have hl0 : IsLocalSubalgebra S0 := by rw [hSe]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.isUnit_or_isUnit_one_sub_of_mem_localization hQ0
  obtain ⟨P1, hP1, hR1O, -, hdom1, -⟩ := exists_isPrime_dominates_residueSubalgebra_localizationAt hρ hA0O hl0
    (by rw [hSe]; exact hAB.trans (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.le_localization _ Q0))
  have hR1W : localizationAt chart P1 ∈ W := hA0W ⟨P1, hP1, rfl⟩
  have hcw : (liftAlongResidueMap hρ hRwO hlw w' hres).IsCentredAt (localizationAt chart P1) :=
    liftAlongResidueMap_isCentredAt_of_dominates hρ hOv hWv hRwW hRwO hlw w' hres (hPt.loc w') hR1W hR1O
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.isUnit_or_isUnit_one_sub_of_mem_localization hP1) hdom1 hc0
  have hnormJ : ∀ J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, F.IsAdmissibleIdeal F.X J →
      idealNorm F.X J (liftAlongResidueMap hρ hRwO hlw w' hres) = idealNorm FH.X (pullbackAlong W O ρ (pullback F.X J)) w' := by
    intro J hJ
    rw [← hPt.norm_pull F.var hWv hMod.1 hJ.1 ⟨_, hR1W, hcw⟩]
    have hJW : IsCoherentIdeal W (pullback F.X J) := (hI.pull_idl F.var (isOpenSubspace_self hWv) hMod.1 hJ.1).1
    exact idealNorm_liftAlongResidueMap hρ hOv hPt hI hWv hJW FH.var hRwW hRwO hlw w' hres hS0 hc0 hR1W hR1O hdom1
  refine ⟨liftAlongResidueMap hρ hRwO hlw w' hres, ⟨?_, ?_⟩, liftAlongResidueMap_pointOverResidue hρ hRwO hlw w' hres, hnormJ, ?_⟩
  · have ht : liftAlongResidueMap hρ hRwO hlw w' hres ∈ F.tube W := ⟨hRwX, hRw1, _, hR1W, hcw⟩
    rw [htube] at ht; exact ht
  · rw [hnormJ F.π ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.blowupModelProperties p).self F).2, ← hwn]
    exact idealNorm_congr FH.X (fun S hS => (hFH.2.1 S hS).symm) w'
  · intro R hR hRO S _ hdS hcS
    exact liftAlongResidueMap_isCentredAt_of_dominates hρ hOv hWv hRwW hRwO hlw w' hres (hPt.loc w') hR hRO (isLocalSubalgebra_of_mem hWv hR) hdS hcS

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties
