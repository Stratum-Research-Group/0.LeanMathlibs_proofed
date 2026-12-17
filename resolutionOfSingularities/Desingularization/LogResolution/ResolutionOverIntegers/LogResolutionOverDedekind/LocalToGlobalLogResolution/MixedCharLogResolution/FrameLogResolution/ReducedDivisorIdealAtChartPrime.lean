import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ChartLocalizationSncCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PullbackSpanOfDominates
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing

universe u

noncomputable section

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncAtChartLocalization

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.OpenSncLocus Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem pullback_subset_of_dominates (W : PointSpace k K) (J : IdealSheaf k K) {R₀ R : Subalgebra k K} (hd : Dominates R R₀) :
    pullback W J R₀ ⊆ pullback W J R := by
  intro f hf
  have : f ∈ spanIn R (pullback W J R₀) := Submodule.subset_span hf
  unfold pullback at this ⊢
  rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.SimplicialReduction.spanIn_spanIn_of_le hd.1] at this
  have hsub : {f | ∃ R₁ ∈ W, Dominates R₀ R₁ ∧ f ∈ J R₁} ⊆
      {f | ∃ R₁ ∈ W, Dominates R R₁ ∧ f ∈ J R₁} := by
    rintro g ⟨Rx, hRx, hdx, hg⟩
    exact ⟨Rx, hRx, ⟨hdx.1.trans hd.1, fun y hy => hd.2 (hdx.2 hy)⟩, hg⟩
  exact Submodule.span_mono (R := R) hsub this

theorem idealMul_eq_spanIn_mul_of_eq_spanIn (I J : IdealSheaf k K) (R : Subalgebra k K) (a t : K) (hI : I R = spanIn R {a})
    (hJ : J R = spanIn R {t}) : idealMul I J R = spanIn R {a * t} := by
  unfold idealMul
  rw [hI, hJ]
  unfold spanIn
  congr 1
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro f ⟨a', ha', b', hb', rfl⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 ha'
    obtain ⟨r', rfl⟩ := Submodule.mem_span_singleton.1 hb'
    exact Submodule.mem_span_singleton.2 ⟨r * r', (smul_mul_smul_comm r a r' t).symm⟩
  · refine Submodule.span_mono ?_
    rintro _ rfl
    exact ⟨a, Submodule.subset_span rfl, t, Submodule.subset_span rfl, rfl⟩

end

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]

theorem le_localizationAt (B : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (P : Ideal B) : B ≤ localizationAt B P :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem exists_mem_spec_chartRing_dominates {m : ℕ} (c : ChartDatum p K m) (e : ℕ) (P : Ideal (c.blowupChart e)) [hP : P.IsPrime] :
    ∃ RA ∈ spec c.A, Dominates (localizationAt (c.blowupChart e) P) RA := by
  obtain ⟨RA, ⟨hRA, hd⟩, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.existsUnique_mem_spec_dominates (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalSubalgebra_localizationAt hP)
    ((c.chartRing_le_fractionChart.trans (c.fractionChart_le_blowupChart e)).trans (le_localizationAt _ P))
  exact ⟨RA, hRA, hd⟩

theorem pullback_localizationAt_eq_spanIn_boundaryGenerator (h : ComponentSetting p K) (MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (c : ChartDatum p K h.m) (hc : IsAdaptedChartDatum h MM c) (e : ℕ)
    (P : Ideal (c.blowupChart e)) [hP : P.IsPrime] :
    pullback h.F.X h.F.π (localizationAt (c.blowupChart e) P) = spanIn (localizationAt (c.blowupChart e) P) {c.π₀} := by
  obtain ⟨RA, hRA, hd⟩ := exists_mem_spec_chartRing_dominates c e P
  obtain ⟨J, -, hWa⟩ := h.model
  have hRAW : RA ∈ h.Wa := hc.inWa hRA
  have hRAW' := hRAW
  rw [hWa] at hRAW'
  obtain ⟨RX, hRX, -, -, -, -, -, -, hdX⟩ := hRAW'
  have hlocA : IsLocalSubalgebra RA := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_spec_iff.1 hRA).1
  rw [RadicalPullbackPowers.pullback_eq_spanIn_of_dominates p h.F.var h.F.π (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalSubalgebra_localizationAt hP) hRX
    (RadicalPullbackPowers.dominates_trans p hd hdX)]
  have h1 := hc.πgen RA hRA
  rw [RadicalPullbackPowers.pullback_eq_spanIn_of_dominates p h.F.var h.F.π hlocA hRX hdX] at h1
  rw [← Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.SimplicialReduction.spanIn_spanIn_of_le hd.1, h1, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.SimplicialReduction.spanIn_spanIn_of_le hd.1]

theorem subsingleton_divisors_le_localizationAt (h : ComponentSetting p K) (j0 MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (JJ : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (hy : BlowupHypotheses h j0 MM JJ)
    (c : ChartDatum p K h.m) (hc : IsAdaptedChartDatum h MM c) (e : ℕ) (P : Ideal (c.blowupChart e)) [P.IsPrime]
    (hO : localizationAt (c.blowupChart e) P ≤ h.O) (hZ : (1 : K) ∉ pullback h.F.X h.F.π (localizationAt (c.blowupChart e) P)) :
    ∀ i, {O | O ∈ h.D i ∧ localizationAt (c.blowupChart e) P ≤ O}.Subsingleton := by
  obtain ⟨RA, hRA, hd⟩ := exists_mem_spec_chartRing_dominates c e P
  have hRAW : RA ∈ h.Wa := hc.inWa hRA
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · have key : ∀ O ∈ h.D 0, localizationAt (c.blowupChart e) P ≤ O → O = h.O := fun O hO' hle => by
      by_contra hne
      exact hy.sep RA hRAW O hO' hne ⟨hd.1.trans hO, hd.1.trans hle⟩
    rintro O1 ⟨h1, l1⟩ O2 ⟨h2, l2⟩
    rw [key O1 h1 l1, key O2 h2 l2]
  · have hZA : (1 : K) ∉ pullback h.F.X h.F.π RA := fun h1 => hZ (pullback_subset_of_dominates _ _ hd h1)
    have hs := (hy.snc RA hRAW hZA).2 j
    rintro O1 ⟨h1, l1⟩ O2 ⟨h2, l2⟩
    exact hs ⟨h1, hd.1.trans l1⟩ ⟨h2, hd.1.trans l2⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncAtChartLocalization


namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncAtChartLocalization

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses

def ReducedDivisorIdealAtChartPrime (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : Prop :=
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
      Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal h.D (localizationAt (c.blowupChart e) P) =
        spanIn (localizationAt (c.blowupChart e) P) {((c.f / c.g ^ e) *
          ∏ j : Fin s, (c.fs (σ j) / ∏ l, ((x l : c.fractionChart) : K) ^ b (σ j) l))}

set_option maxHeartbeats 850000 in
theorem boundaryAtLocalizationOfChart_of_reducedDivisorIdealAtChartPrime (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] (hD : ReducedDivisorIdealAtChartPrime.{u} p) : BoundaryAtLocalizationOfChart.{u} p := by
  intro K _ _ _ h _ j0 MM JJ hy c hc e P hP hu hπ hW hO hZ r s x y σ γ α b hy1 hα1 hreg hrsp hg hπ' hf
  refine ⟨?_, subsingleton_divisors_le_localizationAt h j0 MM JJ hy c hc e P hO hZ⟩
  unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors
  rw [idealMul_eq_spanIn_mul_of_eq_spanIn _ _ _ _ _ (pullback_localizationAt_eq_spanIn_boundaryGenerator h MM c hc e P)
    (hD K h j0 MM JJ hy c hc e P hu hπ hW hO hZ r s x y σ γ α b hy1 hα1 hreg hrsp hg hπ' hf), mul_assoc]
  rfl

theorem sncAtLocalizationOfChart_of_reducedDivisorIdealAtChartPrime (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] (hD : ReducedDivisorIdealAtChartPrime.{u} p) : SncAtLocalizationOfChart.{u} p :=
  sncAtLocalizationOfChart_of_boundaryAtLocalizationOfChart p (boundaryAtLocalizationOfChart_of_reducedDivisorIdealAtChartPrime p hD)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncAtChartLocalization

end
