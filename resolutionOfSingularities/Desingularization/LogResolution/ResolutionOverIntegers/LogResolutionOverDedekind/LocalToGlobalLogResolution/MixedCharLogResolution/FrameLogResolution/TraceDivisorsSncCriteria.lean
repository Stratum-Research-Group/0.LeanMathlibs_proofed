import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.TraceComponentLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapLift Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.TraceSnc
open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CompositeValuationRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.TraceSnc

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem traceDivisorsSncOverBoundary_of_radicalBoundaryEqRadicalProd (h1 : ResidueParametersGenerate.{u} p) (h2 : TraceComponentIsLocalization.{u} p) (h3 : RadicalBoundaryEqRadicalProd.{u} p) : TraceDivisorsSncOverBoundary.{u} p := by
  intro K _ _ _ F hF m D hD hDS W hW O hOD KH _ _ _ ρ hρ FH hFH V hVW hsnc hprin S hS h1S
  obtain ⟨R, hRV, hRO, rfl⟩ := hS
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.idealSheafAxioms p
  obtain ⟨hWv, -, -, hπQ, -, hiff⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.blowupModelProperties p).var hW
  have hO := (hD.1 0).2 O hOD
  have hOv : IsValuationSubalgebra O := hO.2.1.1
  have hN := residueImageIntegrallyClosedOffBoundary_of_imagePointNormalOffBoundary p (imagePointNormalOffBoundary p)
  have hSn := residueImageNormalOverBoundary p
  have hNV : ∀ R ∈ V, R ≤ O → IsNormal (residueSubalgebra O ρ R) := by
    intro R hRV hRO
    by_cases h1 : (1 : K) ∈ pullback F.X F.π R
    · obtain ⟨hRX, h1X⟩ := (hiff R).1 ⟨hVW.1 hRV, h1⟩
      exact hN K F hF D hD O hOD KH ρ hρ R hRX h1X hRO
    · exact hSn K F hF D hD W hW O hOD KH ρ hρ R (hVW.1 hRV) hRO h1 (hsnc R hRV h1)
  have hSX : residueSubalgebra O ρ R ∈ FH.X := by
    rw [hFH.1]; exact residueSubalgebra_mem_normalizedClosure hρ hWv (hVW.1 hRV) hRO (hNV R hRV hRO)
  obtain ⟨g, hg⟩ := hprin R hRV
  have hsub : pullback F.X F.π R ⊆ R := MonomialBlowupCenter.pullback_boundaryIdeal_subset F R
  have hgR : g ∈ R := hsub (by rw [hg]; exact Submodule.subset_span rfl)
  have hgen : pullback FH.X FH.π (residueSubalgebra O ρ R) = spanIn (residueSubalgebra O ρ R) {ρ ⟨g, hRO hgR⟩} := by
    rw [hI.pull_self FH.var FH.idl hSX, hFH.2.1 _ hSX]
    exact pullbackAlong_residueSubalgebra_eq_spanIn_singleton hρ hOv hI hWv hπQ.1 (hVW.1 hRV) hRO hg (hRO hgR)
  have hZ : (1 : K) ∉ pullback F.X F.π R := by
    intro h1R
    apply h1S
    rw [hgen]
    rw [hg] at h1R
    obtain ⟨c, hc, e⟩ := mem_spanIn_singleton_iff.1 h1R
    refine mem_spanIn_singleton_iff.2 ⟨ρ ⟨c, hRO hc⟩, apply_mem_residueSubalgebra hRO hc, ?_⟩
    rw [← map_mul]
    have : (⟨c, hRO hc⟩ * ⟨g, hRO hgR⟩ : O) = 1 := Subtype.ext e.symm
    rw [this, map_one]
  let hs : ComponentSetting p K :=
    { F := F, okF := hF, m := m, D := D, dd := hD, sat := hDS,
      Wa := W, model := hW, O := O, hO := hOD, KH := KH, ρ := ρ, res := hρ, FH := FH, hfr := hFH }
  have : TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) hs.KH := inferInstanceAs (TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH)
  obtain ⟨d, hdR, hdg⟩ := exists_traceLocalData hs (R := R) (hVW.1 hRV) hRO (hsnc R hRV hZ) hg
  subst hdR hdg
  exact isSncWithDivisors_traceDivisors_residuePoint h1 h2 h3 d hZ hSX hgen

theorem traceDivisorsSncOverBoundary_of_traceComponentIsLocalization (h2 : TraceComponentIsLocalization.{u} p) (hLe : BoundarySubsetRadicalProd.{u} p) : TraceDivisorsSncOverBoundary.{u} p :=
  traceDivisorsSncOverBoundary_of_radicalBoundaryEqRadicalProd (residueParametersGenerate p) h2 (radicalBoundaryEqRadicalProd_of_boundarySubsetRadicalProd p hLe)

theorem traceDivisorsSncOverBoundary_of_boundarySubsetRadicalProd (hLe : BoundarySubsetRadicalProd.{u} p) : TraceDivisorsSncOverBoundary.{u} p :=
  traceDivisorsSncOverBoundary_of_traceComponentIsLocalization (traceComponentIsLocalization p) hLe

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.TraceSnc
