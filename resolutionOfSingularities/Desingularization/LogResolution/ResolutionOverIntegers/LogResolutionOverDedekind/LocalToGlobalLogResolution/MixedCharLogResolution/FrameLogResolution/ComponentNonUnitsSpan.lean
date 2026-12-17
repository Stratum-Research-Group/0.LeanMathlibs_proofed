import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.DivisorComponentsAtChartPrime
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.NonUnitsContraction
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing

universe u

noncomputable section

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncAtChartLocalization

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.OpenSncLocus Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitToricChart

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]

theorem mem_spec_chartRing_and_one_mem_pullback (h : ComponentSetting p K) (MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (c : ChartDatum p K h.m) (hc : IsAdaptedChartDatum h MM c) (e : ℕ)
    (P : Ideal (c.blowupChart e)) [P.IsPrime] {O : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hOX : O ∈ h.F.X) (hOπ : (1 : K) ∈ h.F.π O)
    (hLO : localizationAt (c.blowupChart e) P ≤ O) : O ∈ spec c.A ∧ (1 : K) ∈ pullback h.F.X h.F.π O := by
  obtain ⟨hvar, -, -, -, -, hiff⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties p).var h.model
  obtain ⟨hOW, hOp⟩ := (hiff O).2 ⟨hOX, hOπ⟩
  obtain ⟨A', -, hOA', -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties p).pt hvar hOW
  have hloc : IsLocalSubalgebra O := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_spec_iff.1 hOA').1
  obtain ⟨RA, ⟨hRA, hd⟩, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.existsUnique_mem_spec_dominates hloc
    (((c.chartRing_le_fractionChart.trans (c.fractionChart_le_blowupChart e)).trans (le_localizationAt _ P)).trans hLO)
  have := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties p).dom_eq hvar (hc.inWa hRA) hOW hloc hd (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.dominates_refl O)
  exact ⟨this ▸ hRA, hOp⟩

theorem boundaryGenerator_notMem_nonUnitsIn (h : ComponentSetting p K) (MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (c : ChartDatum p K h.m) (hc : IsAdaptedChartDatum h MM c)
    {O : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hOA : O ∈ spec c.A) (h1 : (1 : K) ∈ pullback h.F.X h.F.π O) :
    c.π₀ ∉ nonUnitsIn O := by
  intro hn
  rw [hc.πgen O hOA] at h1
  obtain ⟨r, hr, hr1⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionLocalChart.mem_spanIn_singleton_iff.1 h1
  have := mul_mem_nonUnitsIn hr hn
  rw [← hr1] at this
  exact this.2 ⟨O.one_mem, one_ne_zero, by simpa using O.one_mem⟩

theorem eq_span_of_mem_minimalPrimes_of_prime_dvd {R : Type u} [CommRing R] {q : Ideal R} {w t : R}
    (hmin : q ∈ (Ideal.span {w}).minimalPrimes) (ht : Prime t) (htw : t ∣ w) (htq : t ∈ q) :
    q = Ideal.span {t} := by
  rw [Ideal.minimalPrimes, Set.mem_ofPred_eq, Ideal.IsMinimalPrime, minimal_iff] at hmin
  refine hmin.2 ⟨(Ideal.span_singleton_prime ht.ne_zero).2 ht, ?_⟩ ?_
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton]; exact htw
  · rw [Ideal.span_le, Set.singleton_subset_iff]; exact htq

theorem nonUnitsIn_component_inter_localizationAt_eq_spanIn (h : ComponentSetting p K) (MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (c : ChartDatum p K h.m) (hc : IsAdaptedChartDatum h MM c) (e : ℕ)
    (P : Ideal (c.blowupChart e)) [P.IsPrime] (hO : localizationAt (c.blowupChart e) P ≤ h.O)
    (r s : ℕ) (x : Fin r → c.fractionChart) (y : Fin h.m → c.fractionChart) (σ : Fin s ↪ Fin h.m) (b : Fin h.m → Fin r → ℕ)
    (hreg : IsRegularLocalRing (Localization.AtPrime P))
    (hrsp : IsPartOfRegularSystemOfParameters (Localization.AtPrime P)
        (Fin.append (Fin.append (fun l => blowupStalkImage (c.fractionChart_le_blowupChart e) P (x l))
            (fun j => blowupStalkImage (c.fractionChart_le_blowupChart e) P (y (σ j))))
          (fun _ : Fin 1 => algebraMap _ (Localization.AtPrime P) (c.quotientCoordinate e))))
    (hf : ∀ i, ∃ Y η : Localization.AtPrime P, IsUnit η ∧
        blowupStalkImage (c.fractionChart_le_blowupChart e) P (⟨c.fs i, c.chartRing_le_fractionChart (hc.fsA i)⟩ : c.fractionChart) =
          (∏ l, blowupStalkImage (c.fractionChart_le_blowupChart e) P (x l) ^ b i l) * Y ∧
        Y - η * blowupStalkImage (c.fractionChart_le_blowupChart e) P (y i) ∈ Ideal.span {algebraMap _ (Localization.AtPrime P) (c.quotientCoordinate e)}) :
    nonUnitsIn h.O ∩ (localizationAt (c.blowupChart e) P : Set K) = spanIn (localizationAt (c.blowupChart e) P) {c.f / c.g ^ e} := by
  obtain ⟨hOX, hOdvr, hOπ⟩ := (h.dd.1 0).2 h.O h.hO
  obtain ⟨hOA, -⟩ := mem_spec_chartRing_and_one_mem_pullback h MM c hc e P hOX hOπ hO
  have hAO : c.A ≤ h.O := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hOA
  have hfO : c.f ∈ nonUnitsIn h.O := by
    have h1 : c.f ∈ spanIn h.O {c.f} := Submodule.subset_span rfl
    rw [← hc.divO h.O hOA] at h1
    exact h1.2 h.O h.hO le_rfl
  have hgU : IsUnitIn h.O c.g := by
    by_contra hn
    exact hc.gunit (hAO hc.unitGenerator_mem_chartRing) ((h.res.2 ⟨c.g, hAO hc.unitGenerator_mem_chartRing⟩).2 hn)
  have huO : c.f / c.g ^ e ∈ nonUnitsIn h.O := by
    rw [div_eq_inv_mul, ← inv_pow]
    exact mul_mem_nonUnitsIn (pow_mem hgU.2.2 e) hfO
  have : IsRegularLocalRing (localizationAt (c.blowupChart e) P) := isRegularLocalRing_localizationAt _ P hreg
  obtain ⟨zL, hind, -, hzu⟩ := exists_independentInCotangent_localizationAt c hc.fsA e P r s x y σ b hreg hrsp hf
  obtain ⟨_, hufd⟩ := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UniqueFactorizationRegularLocal.isDomain_and_uniqueFactorizationMonoid_of_isRegularLocalRing (localizationAt (c.blowupChart e) P)
  have : UniqueFactorizationMonoid (localizationAt (c.blowupChart e) P) := hufd
  have hpr : Prime (zL (Fin.last s)) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.1 (irreducible_of_independentInCotangent zL hind _)
  have hu0 : (zL (Fin.last s) : K) ≠ 0 := fun h0 => hpr.ne_zero (Subtype.ext h0)
  have hmin := nonUnitsContraction_mem_minimalPrimes (A := c.A) (R := localizationAt (c.blowupChart e) P) (O := h.O)
    ((c.chartRing_le_fractionChart.trans (c.fractionChart_le_blowupChart e)).trans (le_localizationAt _ P)) hO hOdvr hOA (zL (Fin.last s)).2 hu0
    (by rw [hzu]; exact huO)
  have hq := eq_span_of_mem_minimalPrimes_of_prime_dvd hmin hpr dvd_rfl (by
    rw [mem_nonUnitsContraction_iff]; rw [hzu]; exact huO)
  ext t
  rw [← hzu, mem_spanIn_singleton_iff_dvd]
  constructor
  · rintro ⟨htO, htL⟩
    refine ⟨htL, ?_⟩
    have : (⟨t, htL⟩ : localizationAt (c.blowupChart e) P) ∈ nonUnitsContraction hO (mem_or_inv_mem_of_isDVRSubalgebra hOdvr) := htO
    rw [hq, Ideal.mem_span_singleton] at this
    exact this
  · rintro ⟨htL, hdv⟩
    have : (⟨t, htL⟩ : localizationAt (c.blowupChart e) P) ∈ nonUnitsContraction hO (mem_or_inv_mem_of_isDVRSubalgebra hOdvr) := by
      rw [hq, Ideal.mem_span_singleton]; exact hdv
    exact ⟨this, htL⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncAtChartLocalization

end
