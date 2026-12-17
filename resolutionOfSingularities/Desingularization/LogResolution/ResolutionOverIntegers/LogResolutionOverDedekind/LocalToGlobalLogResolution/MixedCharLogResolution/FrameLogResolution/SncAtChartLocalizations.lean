import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.NormalizedChartConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.FunctionFieldModels.RegularIsNormal
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

theorem eq_localizationAt_of_isRegularLocalRing {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] (B : Subalgebra k K)
    (hB : ∀ x : K, ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ x = a / b) (P : Ideal B) [hP : P.IsPrime]
    (hreg : IsRegularLocalRing (Localization.AtPrime P)) (R' : Subalgebra k K)
    (hR' : R' ∈ spec (normalization B)) (hdom : Dominates R' (localizationAt B P)) : R' = localizationAt B P := by
  have hBL : B ≤ localizationAt B P := fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  let _ : Algebra B (localizationAt B P) := (Subalgebra.inclusion hBL).toRingHom.toAlgebra
  have : IsLocalization.AtPrime (localizationAt B P) P := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalization_atPrime_localizationAt hP hBL
  let e : Localization.AtPrime P ≃+* localizationAt B P :=
    (IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) (localizationAt B P)).toRingEquiv
  have : IsIntegrallyClosed (Localization.AtPrime P) := Desingularization.LogResolution.SchemeModels.IsIntegrallyClosedOfIsRegular.isIntegrallyClosed_of_isRegularLocalRing _
  have : IsIntegrallyClosed (localizationAt B P) := IsIntegrallyClosed.of_equiv e
  have : IsFractionRing (localizationAt B P) K := IsFractionRing.of_field (R := localizationAt B P) (K := K) fun z => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hB z
    exact ⟨⟨a, hBL ha⟩, ⟨b, hBL hb⟩, rfl⟩
  have : IsScalarTower B (localizationAt B P) K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hcl : ∀ x : K, IsIntegral B x → x ∈ localizationAt B P := fun x hx => by
    obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := localizationAt B P) (K := K)).1
      (IsIntegral.tower_top hx)
    rw [← hy]
    exact y.2
  have hNL : normalization B ≤ localizationAt B P := Algebra.adjoin_le fun x hx => hcl x hx
  obtain ⟨P', hP', rfl⟩ := hR'
  refine le_antisymm (Algebra.adjoin_le ?_) hdom.1
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact hNL hx
  · have hbL : (b : K) ∈ localizationAt B P := hNL b.2
    have hbR : (b : K) ∈ localizationAt (normalization B) P' := Algebra.subset_adjoin (Or.inl b.2)
    have hbinv : (b : K)⁻¹ ∈ localizationAt (normalization B) P' := Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
    have hb0 : (b : K) ≠ 0 := fun h0 => hb (by
      have : b = 0 := Subtype.ext h0
      rw [this]; exact P'.zero_mem)
    by_contra hni
    have hn : (b : K) ∈ nonUnitsIn (localizationAt B P) := ⟨hbL, fun hu => hni hu.2.2⟩
    exact (hdom.2 hn).2 ⟨hbR, hb0, hbinv⟩

def SncAtLocalizationOfChart (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : Prop :=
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
      Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback h.F.X h.F.π) h.D (localizationAt (c.blowupChart e) P)

theorem sncAtNormalizedChartPoints_of_sncAtLocalizationOfChart (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] (hL : SncAtLocalizationOfChart.{u} p) : SncAtNormalizedChartPoints.{u} p := by
  intro K _ _ _ h _ j0 MM JJ hy c hc e P hP hu hπ R' hR' hRO hZ hspec hdom r s x y σ γ α b hy1 hα1 hreg
    hrsp hg hπ' hf
  have hfrac : ∀ z : K, ∃ a ∈ c.blowupChart e, ∃ b ∈ c.blowupChart e, b ≠ 0 ∧ z = a / b := fun z => by
    obtain ⟨a, ha, b, hb, hb0, hz⟩ := hc.chart.2.1 z
    exact ⟨a, c.fractionChart_le_blowupChart e (c.chartRing_le_fractionChart ha), b, c.fractionChart_le_blowupChart e (c.chartRing_le_fractionChart hb), hb0, hz⟩
  obtain rfl := eq_localizationAt_of_isRegularLocalRing (c.blowupChart e) hfrac P hreg R' hspec hdom
  exact hL K h j0 MM JJ hy c hc e P hu hπ hR' hRO hZ r s x y σ γ α b hy1 hα1 hreg hrsp hg hπ' hf

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses
