import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SncAtChartLocalizations
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.CotangentIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.PrincipalSncOfRegularMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.OpenSncLocus

def BoundaryAtLocalizationOfChart (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (h : ComponentSetting p K)
    [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (j0 MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (JJ : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K),
    BlowupHypotheses h j0 MM JJ →
    ∀ (c : ChartDatum p K h.m) (hc : IsAdaptedChartDatum h MM c) (e : ℕ) (P : Ideal (c.blowupChart e)) [P.IsPrime],
      c.quotientCoordinate e ∈ P → (∃ hπ : c.π₀ ∈ c.blowupChart e, (⟨c.π₀, hπ⟩ : c.blowupChart e) ∈ P) →
      localizationAt (c.blowupChart e) P ∈ normalizedBlowup h.Wa (idealMul JJ (powAddDivisorIdeal JJ (h.D 0) e)) → localizationAt (c.blowupChart e) P ≤ h.O →
      (1 : K) ∉ pullback h.F.X h.F.π (localizationAt (c.blowupChart e) P) →
    ∀ (r s : ℕ) (x : Fin r → c.fractionChart) (y : Fin h.m → c.fractionChart) (σ : Fin s ↪ Fin h.m) (γ α : Fin r → ℕ)
      (b : Fin h.m → Fin r → ℕ), (∀ i, i ∉ Set.range σ → y i = 1) → (∀ l, 1 ≤ α l) →
      IsRegularLocalRing (Localization.AtPrime P) →
      IsPartOfRegularSystemOfParameters (Localization.AtPrime P)
        (Fin.append (Fin.append (fun l => blowupStalkImage (c.fractionChart_le_blowupChart e) P (x l))
            (fun j => blowupStalkImage (c.fractionChart_le_blowupChart e) P (y (σ j))))
          (fun _ : Fin 1 => algebraMap _ (Localization.AtPrime P) (c.quotientCoordinate e))) →
      Ideal.span {blowupStalkImage (c.fractionChart_le_blowupChart e) P (⟨c.g, c.chartRing_le_fractionChart hc.unitGenerator_mem_chartRing⟩ : c.fractionChart)} =
        Ideal.span {∏ l, blowupStalkImage (c.fractionChart_le_blowupChart e) P (x l) ^ γ l} →
      Ideal.span {blowupStalkImage (c.fractionChart_le_blowupChart e) P (⟨c.π₀, c.chartRing_le_fractionChart hc.πA⟩ : c.fractionChart)} =
        Ideal.span {∏ l, blowupStalkImage (c.fractionChart_le_blowupChart e) P (x l) ^ α l} →
      (∀ i, ∃ Y η : Localization.AtPrime P, IsUnit η ∧
        blowupStalkImage (c.fractionChart_le_blowupChart e) P (⟨c.fs i, c.chartRing_le_fractionChart (hc.fsA i)⟩ : c.fractionChart) =
          (∏ l, blowupStalkImage (c.fractionChart_le_blowupChart e) P (x l) ^ b i l) * Y ∧
        Y - η * blowupStalkImage (c.fractionChart_le_blowupChart e) P (y i) ∈ Ideal.span {algebraMap _ (Localization.AtPrime P) (c.quotientCoordinate e)}) →
      Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback h.F.X h.F.π) h.D (localizationAt (c.blowupChart e) P) =
          spanIn (localizationAt (c.blowupChart e) P) (Set.singleton (c.π₀ * (c.f / c.g ^ e) *
            ∏ j : Fin s, (c.fs (σ j) / ∏ l, ((x l : c.fractionChart) : K) ^ b (σ j) l))) ∧
        ∀ i, {O | O ∈ h.D i ∧ localizationAt (c.blowupChart e) P ≤ O}.Subsingleton

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses
