import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BaseChangeRealizability
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ProjectiveChartNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.CoherentPullbackAlong
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.TraceDivisorConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem normalizedClosureIsLogRegularOffBoundary_of_residueImage (hRR : ResidueImageRegularNormalOffBoundary.{u} p) : NormalizedClosureIsLogRegularOffBoundary.{u} p := by
  intro K _ _ _ F hF m D hD hS W hW O hO KH _ _ _ ρ hρ S hSX h1
  have hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms p
  obtain ⟨A, hAW, hAO, hSA, R₂, hR₂A, hR₂X, hR₂1, hd⟩ := exists_chart_center_of_one_mem_pullbackAlong p F hW hρ hSX h1
  have hR₂O : R₂ ≤ O := hd.1.trans comap_le
  obtain ⟨hreg, hn⟩ := hRR K F hF D hD hS O hO KH ρ hρ R₂ hR₂X hR₂1 hR₂O
  have he := eq_residueSubalgebra_of_isNormal hb hρ.2 hSA (RadiusTorsor.le_of_mem_spec hR₂A) hd hn
  subst he
  exact LogRegularFrames.isLogRegular_of_one_mem _ _ h1

theorem traceDivisorsAreSaturatedDivisorData_of_sncOffBoundary (hRH : RealizableDivisorNormalization.{u} p) (hRR : ResidueImageRegularNormalOffBoundary.{u} p) (hTraceFinite : TraceDivisorsFinite.{u} p) (hTS : TraceDivisorsSncOffBoundary.{u} p) : TraceDivisorsAreSaturatedDivisorData.{u} p := by
  intro K _ _ _ F hF m D hD hS W hW O hO KH _ _ _ ρ hρ FH hH
  have hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms p
  have hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalVarietyAxioms (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties p
  obtain ⟨hWv, -, -, -, -, hiff⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.blowupModelProperties p).var (K := K) hW
  obtain ⟨hX, hπ, hp⟩ := hH
  have hoff : ∀ S ∈ FH.X, (1 : KH) ∈ FH.π S → ∃ R₂ ∈ F.X, (1 : K) ∈ F.π R₂ ∧ R₂ ≤ O ∧
      Dominates (preimageSubalgebra ρ S) R₂ ∧ S = residueSubalgebra O ρ R₂ := by
    intro S hSX h1
    have h1' : (1 : KH) ∈ pullbackAlong W O ρ (pullback F.X F.π) S := by rw [← hπ S hSX]; exact h1
    have hSX' : S ∈ normalizedClosure W O ρ := by rw [← hX]; exact hSX
    obtain ⟨A, hAW, hAO, hSA, R₂, hR₂A, hR₂X, hR₂1, hd⟩ := exists_chart_center_of_one_mem_pullbackAlong p F hW hρ hSX' h1'
    have hR₂O : R₂ ≤ O := hd.1.trans comap_le
    have hn := (hRR K F hF D hD hS O hO KH ρ hρ R₂ hR₂X hR₂1 hR₂O).2
    exact ⟨R₂, hR₂X, hR₂1, hR₂O, hd, eq_residueSubalgebra_of_isNormal hb hρ.2 hSA (RadiusTorsor.le_of_mem_spec hR₂A) hd hn⟩
  refine ⟨⟨fun i => ⟨hTraceFinite K F hF D hD hS O hO KH ρ hρ i, ?_⟩, ?_⟩, ?_⟩
  · rintro S ⟨R, hRX, hR1, hRO, -, rfl, hdvr⟩
    obtain ⟨hreg, hn⟩ := hRR K F hF D hD hS O hO KH ρ hρ R hRX hR1 hRO
    have hRW : R ∈ W := ((hiff R).2 ⟨hRX, hR1⟩).1
    have hl : IsLocalSubalgebra (residueSubalgebra O ρ R) := (hb.loc_iff).2 hreg.toIsLocalRing
    have hmem : residueSubalgebra O ρ R ∈ normalizedClosure W O ρ := residueSubalgebra_mem_normalizedClosure hb hv hρ.2 hWv hRW hRO hl hn
    have hmemX : residueSubalgebra O ρ R ∈ FH.X := by rw [hX]; exact hmem
    refine ⟨hmemX, hdvr, ?_⟩
    rw [hπ _ hmemX]
    refine Submodule.subset_span ⟨1, R, hRW, hRO, ?_, fun y hy => ⟨y, hy, rfl⟩, (map_one ρ).symm⟩
    show (1 : K) ∈ pullback F.X F.π R
    exact Submodule.subset_span ⟨R, hRX, ⟨le_rfl, subset_rfl⟩, hR1⟩
  · intro S hSX h1
    obtain ⟨R₂, hR₂X, hR₂1, hR₂O, -, rfl⟩ := hoff S hSX h1
    exact hTS K F hF D hD hS W hW O hO KH ρ hρ FH ⟨hX, hπ, hp⟩ R₂ hR₂X hR₂1 hR₂O
  · obtain ⟨hOX, hODVR, hO1⟩ := (hD.1 0).2 O hO
    exact hRH K F hS W hW O ((hiff O).2 ⟨hOX, hO1⟩).1 hODVR KH ρ hρ FH ⟨hX, hπ, hp⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence
