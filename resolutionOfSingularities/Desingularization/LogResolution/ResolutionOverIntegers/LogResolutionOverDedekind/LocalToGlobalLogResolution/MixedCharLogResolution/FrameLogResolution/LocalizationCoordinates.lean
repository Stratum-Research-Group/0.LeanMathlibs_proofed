import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ComponentNonUnitsSpan
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing

universe u

noncomputable section

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncAtChartLocalization

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.OpenSncLocus Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitToricChart

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]

theorem exists_coordinates_localizationAt_blowupChart (h : ComponentSetting p K) (MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (c : ChartDatum p K h.m) (hc : IsAdaptedChartDatum h MM c) (e : ℕ)
    (P : Ideal (c.blowupChart e)) [P.IsPrime] (r s : ℕ) (x : Fin r → c.fractionChart) (y : Fin h.m → c.fractionChart) (σ : Fin s ↪ Fin h.m) (γ α : Fin r → ℕ)
    (b : Fin h.m → Fin r → ℕ) (hy1 : ∀ i, i ∉ Set.range σ → y i = 1)
    (hreg : IsRegularLocalRing (Localization.AtPrime P))
    (hrsp : IsPartOfRegularSystemOfParameters (Localization.AtPrime P)
        (Fin.append (Fin.append (fun l => blowupStalkImage (c.fractionChart_le_blowupChart e) P (x l))
            (fun j => blowupStalkImage (c.fractionChart_le_blowupChart e) P (y (σ j))))
          (fun _ : Fin 1 => algebraMap _ (Localization.AtPrime P) (c.quotientCoordinate e))))
    (hg : Ideal.span {blowupStalkImage (c.fractionChart_le_blowupChart e) P (⟨c.g, c.chartRing_le_fractionChart hc.unitGenerator_mem_chartRing⟩ : c.fractionChart)} =
        Ideal.span {∏ l, blowupStalkImage (c.fractionChart_le_blowupChart e) P (x l) ^ γ l})
    (hπ' : Ideal.span {blowupStalkImage (c.fractionChart_le_blowupChart e) P (⟨c.π₀, c.chartRing_le_fractionChart hc.πA⟩ : c.fractionChart)} =
        Ideal.span {∏ l, blowupStalkImage (c.fractionChart_le_blowupChart e) P (x l) ^ α l})
    (hf : ∀ i, ∃ Y η : Localization.AtPrime P, IsUnit η ∧
        blowupStalkImage (c.fractionChart_le_blowupChart e) P (⟨c.fs i, c.chartRing_le_fractionChart (hc.fsA i)⟩ : c.fractionChart) =
          (∏ l, blowupStalkImage (c.fractionChart_le_blowupChart e) P (x l) ^ b i l) * Y ∧
        Y - η * blowupStalkImage (c.fractionChart_le_blowupChart e) P (y i) ∈ Ideal.span {algebraMap _ (Localization.AtPrime P) (c.quotientCoordinate e)})
    [IsRegularLocalRing (localizationAt (c.blowupChart e) P)] :
    ∃ (xL : Fin r → localizationAt (c.blowupChart e) P) (YL : Fin h.m → localizationAt (c.blowupChart e) P) (uL w : localizationAt (c.blowupChart e) P),
      IndependentInCotangent (Fin.append (Fin.append xL (fun j => YL (σ j))) (fun _ : Fin 1 => uL)) ∧
      (∀ i, (YL i : K) = c.fs i / ∏ l, ((x l : c.fractionChart) : K) ^ b i l) ∧
      (∀ i, i ∉ Set.range σ → IsUnit (YL i)) ∧
      (∀ i, c.fs i = (((∏ l, xL l ^ b i l) * YL i : localizationAt (c.blowupChart e) P) : K)) ∧
      IsUnit w ∧ c.π₀ = ((w * ∏ l, xL l ^ α l : localizationAt (c.blowupChart e) P) : K) ∧ (uL : K) = c.f / c.g ^ e ∧
      ∃ wg : localizationAt (c.blowupChart e) P, IsUnit wg ∧ c.g = ((wg * ∏ l, xL l ^ γ l : localizationAt (c.blowupChart e) P) : K) := by
  obtain ⟨E, hE⟩ := exists_ringEquiv_localization_localizationAt (c.blowupChart e) P
  choose Y η hη hfY hYy using hf
  have hYa : ∀ i, ∃ a, Y i = η i * blowupStalkImage (c.fractionChart_le_blowupChart e) P (y i) +
      a * algebraMap _ (Localization.AtPrime P) (c.quotientCoordinate e) := by
    intro i
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (hYy i)
    exact ⟨a, by rw [ha]; ring⟩
  choose a ha using hYa
  set X' : Fin r → Localization.AtPrime P := fun l => blowupStalkImage (c.fractionChart_le_blowupChart e) P (x l) with hX'
  set u' := algebraMap (c.blowupChart e) (Localization.AtPrime P) (c.quotientCoordinate e) with hu'
  have hind := independentInCotangent_append_of_isUnit_mul_add X' (fun j => blowupStalkImage (c.fractionChart_le_blowupChart e) P (y (σ j))) (fun j => Y (σ j)) u'
    (fun j => η (σ j)) (fun j => a (σ j)) (fun j => hη _) (fun j => ha _) hrsp
  have hind' := independentInCotangent_map_ringEquiv E _ hind
  let ψ : Localization.AtPrime P →+* K := (localizationAt (c.blowupChart e) P).val.toRingHom.comp E.toRingHom
  have hψ : ∀ t : c.blowupChart e, ψ (algebraMap _ _ t) = t := hE
  have hψp : ∀ t : c.fractionChart, ψ (blowupStalkImage (c.fractionChart_le_blowupChart e) P t) = (t : K) := fun t => hψ _
  have hψinj : Function.Injective ψ := Subtype.val_injective.comp E.injective
  have hX0 : ∀ l, X' l ≠ 0 := fun l => by
    have := ne_zero_of_independentInCotangent _ hind (Fin.castAdd 1 (Fin.castAdd s l))
    simpa using this
  have hxK : ∀ l, ((x l : c.fractionChart) : K) ≠ 0 := fun l h0 =>
    hX0 l (hψinj (by rw [map_zero, hX', hψp]; exact h0))
  have hu'm : u' ∈ maximalIdeal (Localization.AtPrime P) := by
    have := hind.1 (Fin.natAdd (r + s) 0)
    simpa using this
  obtain ⟨wu, hw⟩ := (Ideal.span_singleton_eq_span_singleton).1 hπ'
  refine ⟨fun l => E (X' l), fun i => E (Y i), E u', E (↑wu⁻¹ : Localization.AtPrime P), ?_, fun i => ?_,
    fun i hi => ?_, fun i => ?_, (Units.isUnit _).map E, ?_, hψ (c.quotientCoordinate e), ?_⟩
  · convert hind' using 1
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
    · simp
  · have h1 := congrArg ψ (hfY i)
    rw [map_mul, map_prod] at h1
    simp only [map_pow, hψp] at h1
    change ψ (Y i) = _
    rw [eq_div_iff (Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (hxK l)), h1, mul_comm]
  · refine IsUnit.map E ?_
    by_contra hn
    have hYm : Y i ∈ maximalIdeal (Localization.AtPrime P) := (mem_maximalIdeal _).2 hn
    have hη' : η i = Y i - a i * u' := by rw [ha i, hy1 i hi]; simp [blowupStalkImage]
    have : η i ∈ maximalIdeal (Localization.AtPrime P) := by
      rw [hη']; exact Ideal.sub_mem _ hYm (Ideal.mul_mem_left _ _ hu'm)
    exact ((mem_maximalIdeal _).1 this) (hη i)
  · have h1 : c.fs i = ψ ((∏ l, X' l ^ b i l) * Y i) := by
      have := congrArg ψ (hfY i)
      rw [hψp] at this
      exact this
    rw [h1]
    simp [ψ, map_prod, map_pow]
  · have h1 : blowupStalkImage (c.fractionChart_le_blowupChart e) P (⟨c.π₀, c.chartRing_le_fractionChart hc.πA⟩ : c.fractionChart) = ↑wu⁻¹ * ∏ l, X' l ^ α l := by
      rw [← hw, mul_comm, mul_assoc, Units.mul_inv, mul_one]
    have h2 : c.π₀ = ψ (↑wu⁻¹ * ∏ l, X' l ^ α l) := by
      have := congrArg ψ h1
      rw [hψp] at this
      exact this
    rw [h2]
    simp [ψ, map_prod, map_pow]
  · obtain ⟨wg, hwg⟩ := (Ideal.span_singleton_eq_span_singleton).1 hg
    refine ⟨E (↑wg⁻¹ : Localization.AtPrime P), (Units.isUnit _).map E, ?_⟩
    have h1 : blowupStalkImage (c.fractionChart_le_blowupChart e) P (⟨c.g, c.chartRing_le_fractionChart hc.unitGenerator_mem_chartRing⟩ : c.fractionChart) = ↑wg⁻¹ * ∏ l, X' l ^ γ l := by
      rw [← hwg, mul_comm, mul_assoc, Units.mul_inv, mul_one]
    have h2 : c.g = ψ (↑wg⁻¹ * ∏ l, X' l ^ γ l) := by
      have := congrArg ψ h1
      rw [hψp] at this
      exact this
    rw [h2]
    simp [ψ, map_prod, map_pow]

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncAtChartLocalization


namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncAtChartLocalization

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.OpenSncLocus Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitToricChart

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]

theorem exists_nonUnitsIn_inter_eq_spanIn_of_mem_divisors (h : ComponentSetting p K) (MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (c : ChartDatum p K h.m) (hc : IsAdaptedChartDatum h MM c) (e : ℕ)
    (P : Ideal (c.blowupChart e)) [P.IsPrime] (r s : ℕ) (x : Fin r → c.fractionChart) (y : Fin h.m → c.fractionChart) (σ : Fin s ↪ Fin h.m) (γ α : Fin r → ℕ)
    (b : Fin h.m → Fin r → ℕ) (hy1 : ∀ i, i ∉ Set.range σ → y i = 1)
    (hreg : IsRegularLocalRing (Localization.AtPrime P))
    (hrsp : IsPartOfRegularSystemOfParameters (Localization.AtPrime P)
        (Fin.append (Fin.append (fun l => blowupStalkImage (c.fractionChart_le_blowupChart e) P (x l))
            (fun j => blowupStalkImage (c.fractionChart_le_blowupChart e) P (y (σ j))))
          (fun _ : Fin 1 => algebraMap _ (Localization.AtPrime P) (c.quotientCoordinate e))))
    (hg : Ideal.span {blowupStalkImage (c.fractionChart_le_blowupChart e) P (⟨c.g, c.chartRing_le_fractionChart hc.unitGenerator_mem_chartRing⟩ : c.fractionChart)} =
        Ideal.span {∏ l, blowupStalkImage (c.fractionChart_le_blowupChart e) P (x l) ^ γ l})
    (hπ' : Ideal.span {blowupStalkImage (c.fractionChart_le_blowupChart e) P (⟨c.π₀, c.chartRing_le_fractionChart hc.πA⟩ : c.fractionChart)} =
        Ideal.span {∏ l, blowupStalkImage (c.fractionChart_le_blowupChart e) P (x l) ^ α l})
    (hf : ∀ i, ∃ Y η : Localization.AtPrime P, IsUnit η ∧
        blowupStalkImage (c.fractionChart_le_blowupChart e) P (⟨c.fs i, c.chartRing_le_fractionChart (hc.fsA i)⟩ : c.fractionChart) =
          (∏ l, blowupStalkImage (c.fractionChart_le_blowupChart e) P (x l) ^ b i l) * Y ∧
        Y - η * blowupStalkImage (c.fractionChart_le_blowupChart e) P (y i) ∈ Ideal.span {algebraMap _ (Localization.AtPrime P) (c.quotientCoordinate e)}) (hα1 : ∀ l, 1 ≤ α l) :
    ∀ i : Fin h.m, ∀ O ∈ h.D i.succ, localizationAt (c.blowupChart e) P ≤ O → O ≠ h.O → ∃ j : Fin s,
      nonUnitsIn O ∩ (localizationAt (c.blowupChart e) P : Set K) = spanIn (localizationAt (c.blowupChart e) P) {c.fs (σ j) / ∏ l, ((x l : c.fractionChart) : K) ^ b (σ j) l} := by
  intro i O hOD hLO hne
  obtain ⟨hOX, hOdvr, hOπ⟩ := (h.dd.1 i.succ).2 O hOD
  obtain ⟨hOA, h1⟩ := mem_spec_chartRing_and_one_mem_pullback h MM c hc e P hOX hOπ hLO
  have hfsO : c.fs i ∈ nonUnitsIn O := by
    have h2 : c.fs i ∈ spanIn O {c.fs i} := Submodule.subset_span rfl
    rw [← hc.divs i O hOA] at h2
    exact h2.2 O ⟨hOD, hne⟩ le_rfl
  have hπO := boundaryGenerator_notMem_nonUnitsIn h MM c hc hOA h1
  have : IsRegularLocalRing (localizationAt (c.blowupChart e) P) := isRegularLocalRing_localizationAt _ P hreg
  obtain ⟨xL, YL, uL, w, hind, hYK, hunit, hfsEq, hwU, hπEq, -⟩ :=
    exists_coordinates_localizationAt_blowupChart h MM c hc e P r s x y σ γ α b hy1 hreg hrsp hg hπ' hf
  obtain ⟨_, hufd⟩ := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UniqueFactorizationRegularLocal.isDomain_and_uniqueFactorizationMonoid_of_isRegularLocalRing (localizationAt (c.blowupChart e) P)
  have : UniqueFactorizationMonoid (localizationAt (c.blowupChart e) P) := hufd
  have hqp : (nonUnitsContraction hLO (mem_or_inv_mem_of_isDVRSubalgebra hOdvr)).IsPrime := nonUnitsContraction_isPrime hLO (mem_or_inv_mem_of_isDVRSubalgebra hOdvr)
  have hfsq : (∏ l, xL l ^ b i l) * YL i ∈ nonUnitsContraction hLO (mem_or_inv_mem_of_isDVRSubalgebra hOdvr) := by
    show (((∏ l, xL l ^ b i l) * YL i : localizationAt (c.blowupChart e) P) : K) ∈ nonUnitsIn O
    rw [← hfsEq i]; exact hfsO
  have hx0 : ∀ l, xL l ≠ 0 := fun l => by
    have := ne_zero_of_independentInCotangent _ hind (Fin.castAdd 1 (Fin.castAdd s l)); simpa using this
  have hY0 : YL i ≠ 0 := by
    by_cases hi : i ∈ Set.range σ
    · obtain ⟨j, rfl⟩ := hi
      have := ne_zero_of_independentInCotangent _ hind (Fin.castAdd 1 (Fin.natAdd r j)); simpa using this
    · exact (hunit i hi).ne_zero
  have hfs0 : (∏ l, xL l ^ b i l) * YL i ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (hx0 l)) hY0
  rcases hqp.mem_or_mem hfsq with hxq | hYq
  · exfalso
    obtain ⟨l, -, hl⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hqp)).1 hxq
    have hlq := hqp.mem_of_pow_mem _ hl
    have hdv : xL l ∣ w * ∏ l', xL l' ^ α l' :=
      dvd_mul_of_dvd_right (dvd_trans (dvd_pow_self _ (by have := hα1 l; omega))
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ l))) _
    have hm := Ideal.mem_of_dvd _ hdv hlq
    have : ((w * ∏ l', xL l' ^ α l' : localizationAt (c.blowupChart e) P) : K) ∈ nonUnitsIn O := hm
    rw [← hπEq] at this
    exact hπO this
  · by_cases hi : i ∈ Set.range σ
    · obtain ⟨j, rfl⟩ := hi
      refine ⟨j, ?_⟩
      have hpr : Prime (YL (σ j)) := UniqueFactorizationMonoid.irreducible_iff_prime.1 (by
        have := irreducible_of_independentInCotangent _ hind (Fin.castAdd 1 (Fin.natAdd r j)); simpa using this)
      have hmin := nonUnitsContraction_mem_minimalPrimes (A := c.A) (R := localizationAt (c.blowupChart e) P) (O := O)
        ((c.chartRing_le_fractionChart.trans (c.fractionChart_le_blowupChart e)).trans (le_localizationAt _ P)) hLO hOdvr hOA
        ((∏ l, xL l ^ b (σ j) l) * YL (σ j)).2 (fun h0 => hfs0 (Subtype.ext h0)) hfsq
      have hq := eq_span_of_mem_minimalPrimes_of_prime_dvd hmin hpr (dvd_mul_left _ _) hYq
      ext t
      rw [← hYK (σ j), mem_spanIn_singleton_iff_dvd]
      constructor
      · rintro ⟨htO, htL⟩
        refine ⟨htL, ?_⟩
        have : (⟨t, htL⟩ : localizationAt (c.blowupChart e) P) ∈ nonUnitsContraction hLO (mem_or_inv_mem_of_isDVRSubalgebra hOdvr) := htO
        rw [hq, Ideal.mem_span_singleton] at this
        exact this
      · rintro ⟨htL, hdv⟩
        have : (⟨t, htL⟩ : localizationAt (c.blowupChart e) P) ∈ nonUnitsContraction hLO (mem_or_inv_mem_of_isDVRSubalgebra hOdvr) := by
          rw [hq, Ideal.mem_span_singleton]; exact hdv
        exact ⟨this, htL⟩
    · exact absurd (Ideal.eq_top_of_isUnit_mem _ hYq (hunit i hi)) hqp.ne_top

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncAtChartLocalization

end
