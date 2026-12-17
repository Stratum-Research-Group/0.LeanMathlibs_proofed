import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.RegularLocalizationAtChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing

universe u

noncomputable section

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncAtChartLocalization

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.OpenSncLocus Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses

theorem mem_spanIn_singleton_iff_dvd {k K : Type u} [CommRing k] [Field K] [Algebra k K] (R : Subalgebra k K) (z : R)
    (f : K) : f ∈ spanIn R {(z : K)} ↔ ∃ hf : f ∈ R, z ∣ ⟨f, hf⟩ := by
  constructor
  · intro h
    obtain ⟨r, hr, rfl⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionLocalChart.mem_spanIn_singleton_iff.1 h
    refine ⟨R.mul_mem hr z.2, ⟨⟨r, hr⟩, Subtype.ext ?_⟩⟩
    change r * (z : K) = (z : K) * r
    ring
  · rintro ⟨hf, d, hd⟩
    refine Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionLocalChart.mem_spanIn_singleton_iff.2 ⟨d, d.2, ?_⟩
    have hv := congrArg Subtype.val hd
    change f = (z : K) * d at hv
    rw [hv]
    ring

def DivisorComponentsAtChartPrime (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : Prop :=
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
      nonUnitsIn h.O ∩ (localizationAt (c.blowupChart e) P : Set K) = spanIn (localizationAt (c.blowupChart e) P) {c.f / c.g ^ e} ∧
      (∀ i : Fin h.m, ∀ O ∈ h.D i.succ, localizationAt (c.blowupChart e) P ≤ O → O ≠ h.O → ∃ j : Fin s,
        nonUnitsIn O ∩ (localizationAt (c.blowupChart e) P : Set K) = spanIn (localizationAt (c.blowupChart e) P) {c.fs (σ j) / ∏ l, ((x l : c.fractionChart) : K) ^ b (σ j) l}) ∧
      ∀ j : Fin s, ∃ O ∈ h.D (σ j).succ, localizationAt (c.blowupChart e) P ≤ O ∧
        nonUnitsIn O ∩ (localizationAt (c.blowupChart e) P : Set K) = spanIn (localizationAt (c.blowupChart e) P) {c.fs (σ j) / ∏ l, ((x l : c.fractionChart) : K) ^ b (σ j) l}

theorem reducedDivisorIdealAtChartPrime_of_divisorComponentsAtChartPrime (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] (hC : DivisorComponentsAtChartPrime.{u} p) : ReducedDivisorIdealAtChartPrime.{u} p := by
  intro K _ _ _ h _ j0 MM JJ hy c hc e P hP hu hπ hW hO hZ r s x y σ γ α b hy1 hα1 hreg hrsp hg hπ' hf
  obtain ⟨hCO, hoth, hex⟩ :=
    hC K h j0 MM JJ hy c hc e P hu hπ hW hO hZ r s x y σ γ α b hy1 hα1 hreg hrsp hg hπ' hf
  have : IsRegularLocalRing (localizationAt (c.blowupChart e) P) := isRegularLocalRing_localizationAt _ P hreg
  obtain ⟨zL, hind, hzY, hzu⟩ := exists_independentInCotangent_localizationAt c hc.fsA e P r s x y σ b hreg hrsp hf
  obtain ⟨_, hufd⟩ := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UniqueFactorizationRegularLocal.isDomain_and_uniqueFactorizationMonoid_of_isRegularLocalRing (localizationAt (c.blowupChart e) P)
  have : UniqueFactorizationMonoid (localizationAt (c.blowupChart e) P) := hufd
  have hG : (((∏ k, zL k : localizationAt (c.blowupChart e) P)) : K) =
      c.f / c.g ^ e * ∏ j : Fin s, (c.fs (σ j) / ∏ l, ((x l : c.fractionChart) : K) ^ b (σ j) l) := by
    rw [show ((∏ k, zL k : localizationAt (c.blowupChart e) P) : K) = ∏ k, (zL k : K) from
      map_prod (localizationAt (c.blowupChart e) P).val _ _, Fin.prod_univ_castSucc, hzu, mul_comm]
    simp only [hzY]
  rw [← hG]
  ext f
  constructor
  · rintro ⟨hfL, hfD⟩
    have hdv : ∀ k, zL k ∣ (⟨f, hfL⟩ : localizationAt (c.blowupChart e) P) := fun k => by
      induction k using Fin.lastCases with
      | last =>
        have h1 : f ∈ nonUnitsIn h.O ∩ (localizationAt (c.blowupChart e) P : Set K) :=
          ⟨hfD h.O (Set.mem_iUnion.2 ⟨0, h.hO⟩) hO, hfL⟩
        rw [hCO, ← hzu, mem_spanIn_singleton_iff_dvd] at h1
        exact h1.2
      | cast j =>
        obtain ⟨O, hOD, hLO, hOeq⟩ := hex j
        have h1 : f ∈ nonUnitsIn O ∩ (localizationAt (c.blowupChart e) P : Set K) :=
          ⟨hfD O (Set.mem_iUnion.2 ⟨_, hOD⟩) hLO, hfL⟩
        rw [hOeq, ← hzY j, mem_spanIn_singleton_iff_dvd] at h1
        exact h1.2
    exact (mem_spanIn_singleton_iff_dvd _ _ _).2 ⟨hfL, prod_dvd_of_independentInCotangent zL hind _ hdv⟩
  · intro hf'
    obtain ⟨hfL, hGd⟩ := (mem_spanIn_singleton_iff_dvd _ _ _).1 hf'
    have hdv : ∀ k, zL k ∣ (⟨f, hfL⟩ : localizationAt (c.blowupChart e) P) := fun k =>
      dvd_trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ k)) hGd
    refine ⟨hfL, fun O hOD hLO => ?_⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hOD
    by_cases hOO : O = h.O
    · subst hOO
      have h1 : f ∈ spanIn (localizationAt (c.blowupChart e) P) {((zL (Fin.last s) : localizationAt (c.blowupChart e) P) : K)} :=
        (mem_spanIn_singleton_iff_dvd _ _ _).2 ⟨hfL, hdv _⟩
      rw [hzu, ← hCO] at h1
      exact h1.1
    · induction i using Fin.cases with
      | zero =>
        exfalso
        obtain ⟨RA, hRA, hd⟩ := exists_mem_spec_chartRing_dominates c e P
        exact hy.sep RA (hc.inWa hRA) O hi hOO ⟨hd.1.trans hO, hd.1.trans hLO⟩
      | succ i =>
        obtain ⟨j, hj⟩ := hoth i O hi hLO hOO
        have h1 : f ∈ spanIn (localizationAt (c.blowupChart e) P) {((zL (Fin.castSucc j) : localizationAt (c.blowupChart e) P) : K)} :=
          (mem_spanIn_singleton_iff_dvd _ _ _).2 ⟨hfL, hdv _⟩
        rw [hzY j, ← hj] at h1
        exact h1.1

theorem sncAtLocalizationOfChart_of_divisorComponentsAtChartPrime (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] (hC : DivisorComponentsAtChartPrime.{u} p) : SncAtLocalizationOfChart.{u} p :=
  sncAtLocalizationOfChart_of_reducedDivisorIdealAtChartPrime p (reducedDivisorIdealAtChartPrime_of_divisorComponentsAtChartPrime p hC)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncAtChartLocalization

end
