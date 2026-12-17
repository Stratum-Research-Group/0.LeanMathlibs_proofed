import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ChartDatumWithUnitGenerator
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Submodule
open scoped Pointwise

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartDatumCover

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]

theorem span_powAddDivisorIdeal_eq {R R' : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hRR' : R ≤ R') {JJ : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}
    {Ds : Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)} {e : ℕ} {S : Set K} {f : K}
    (hJ : JJ R = spanIn R S) (hD : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal Ds R = spanIn R {f}) :
    span R' (powAddDivisorIdeal JJ Ds e R) = span R' S ^ e ⊔ span R' {f} := by
  show span R' ((span R (idealPow JJ e R ∪ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal Ds R) : Submodule R K) : Set K) = _
  rw [span_span_of_le hRR', span_union, hD]
  unfold spanIn
  rw [span_span_of_le hRR']
  congr 1
  show span R' (((span R (JJ R)) ^ e : Submodule R K) : Set K) = _
  rw [hJ]
  unfold spanIn
  rw [span_eq, span_pow, span_span_of_le hRR', ← span_pow]

theorem span_idealMul_powAddDivisorIdeal_eq {R R' : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hRR' : R ≤ R') {JJ : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}
    {Ds : Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)} {e : ℕ} {S : Set K} {f : K}
    (hJ : JJ R = spanIn R S) (hD : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal Ds R = spanIn R {f}) :
    span R' (idealMul JJ (powAddDivisorIdeal JJ Ds e) R) = span R' S * (span R' S ^ e ⊔ span R' {f}) := by
  rw [span_idealMul hRR', span_powAddDivisorIdeal_eq hRR' hJ hD, hJ]
  unfold spanIn
  rw [span_span_of_le hRR']

theorem exists_generator_dominates_localizationAt_blowupChart {h : ComponentSetting p K} {j0 MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} {JJ : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}
    (H : BlowupHypotheses h j0 MM JJ) {c : ChartDatum p K h.m} (hc : IsChartDatumWithUnitGenerator h MM c) (e : ℕ) {R R' : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}
    (hR : R ∈ spec c.A) {j : K} (hj : j ∈ idealMul JJ (powAddDivisorIdeal JJ (h.D 0) e) R) (hj0 : j ≠ 0)
    (hR' : R' ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (Algebra.adjoin (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)
      ((R : Set K) ∪ (fun f => f / j) '' idealMul JJ (powAddDivisorIdeal JJ (h.D 0) e) R))))
    (hdom : Dominates R' R) (hO : R' ≤ h.O) (hZ : (1 : K) ∉ pullback h.F.X h.F.π R') :
    ∃ g ∈ c.S, g ≠ 0 ∧ IsUnitIn h.O g ∧ ∃ P : Ideal ((withGenerator c g).blowupChart e), P.IsPrime ∧ (withGenerator c g).quotientCoordinate e ∈ P ∧
      (∃ hπ : (withGenerator c g).π₀ ∈ (withGenerator c g).blowupChart e, (⟨(withGenerator c g).π₀, hπ⟩ : (withGenerator c g).blowupChart e) ∈ P) ∧
      R' ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization ((withGenerator c g).blowupChart e)) ∧ Dominates R' (localizationAt ((withGenerator c g).blowupChart e) P) := by
  have hb : ChartAxioms (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p
  have hRR' : R ≤ R' := hdom.1
  have hL' : IsLocalSubalgebra R' := (hb.spec_iff.1 hR').1
  have hN' : IsNormal R' := NormalizedBlowupProperties.isNormal_of_mem_spec (NormalizedBlowupProperties.isNormal_normalization hb _) hR'
  have hdivj : ∀ x ∈ idealMul JJ (powAddDivisorIdeal JJ (h.D 0) e) R, x / j ∈ R' := fun x hx =>
    NormalizedBlowupProperties.le_of_mem_spec hR' (NormalizedBlowupProperties.le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)))
  have hAR : c.A ≤ R := NormalizedBlowupProperties.le_of_mem_spec hR
  have hJJ : JJ R = spanIn R c.S := (H.jj R (hc.inWa hR) (hc.off R hR)).trans (hc.preJ R hR)
  have hD : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (h.D 0) R = spanIn R {c.f} := hc.divO R hR
  have hSR' : c.S ⊆ R' := fun s hs => hRR' (hAR (hc.sA hs))
  have hRO : R ≤ h.O := hRR'.trans hO
  have hfO : c.f ∈ nonUnitsIn h.O := by
    have : c.f ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (h.D 0) R := by
      rw [hD]; exact NormalizedBlowupProperties.subset_spanIn R {c.f} (Set.mem_singleton _)
    exact this.2 h.O h.hO hRO
  have hspan : span R' {j} = span R' c.S * (span R' c.S ^ e ⊔ span R' {c.f}) := by
    rw [← span_idealMul_powAddDivisorIdeal_eq hRR' hJJ hD]
    apply le_antisymm
    · rw [span_le, Set.singleton_subset_iff]; exact subset_span hj
    · rw [span_le]; intro x hx
      refine mem_span_singleton_iff.2 ⟨x / j, hdivj x hx, ?_⟩
      rw [div_mul_cancel₀ _ hj0]
  obtain ⟨g0, hg0S, hg0U⟩ := hc.gex
  obtain ⟨g, hgS, hg0, hgU, hsg, hfg, hju⟩ := exists_unitGenerator_of_span_eq_mul hb hL' hO e hSR' hfO hg0S hg0U hj0 hspan
  refine ⟨g, hgS, hg0, hgU, ?_⟩
  have hR1R' : (withGenerator c g).fractionChart ≤ R' := Algebra.adjoin_le (Set.union_subset (hAR.trans hRR')
    (by rintro _ ⟨s, hs, rfl⟩; exact hsg s hs))
  have hBR' : (withGenerator c g).blowupChart e ≤ R' := Algebra.adjoin_le (Set.union_subset hR1R'
    (by rintro _ ⟨x, hx, rfl⟩; rw [Set.mem_singleton_iff.1 hx]; exact hfg))
  have hNB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization ((withGenerator c g).blowupChart e) ≤ R' := NormalizedBlowupProperties.normalization_le hb hBR' hN'
  obtain ⟨R'', ⟨hR''s, hdR''⟩, -⟩ := hb.centre hL' hNB
  have hBR'' : (withGenerator c g).blowupChart e ≤ R'' := (NormalizedBlowupProperties.le_normalization _).trans (NormalizedBlowupProperties.le_of_mem_spec hR''s)
  have hAB : c.A ≤ (withGenerator c g).blowupChart e := (withGenerator c g).chartRing_le_fractionChart.trans ((withGenerator c g).fractionChart_le_blowupChart e)
  have hRR'' : R ≤ R'' := NormalizedBlowupProperties.le_of_isLocalizationOf_of_dominates (hb.spec_iff.1 hR).2 (hAB.trans hBR'') hRR' hdR''
  have hN'' : IsNormal R'' := NormalizedBlowupProperties.isNormal_of_mem_spec (NormalizedBlowupProperties.isNormal_normalization hb _) hR''s
  have hsg'' : ∀ s ∈ c.S, s * g⁻¹ ∈ R'' := fun s hs => by
    rw [← div_eq_mul_inv]
    exact hBR'' ((withGenerator c g).fractionChart_le_blowupChart e (Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩)))
  have hfg'' : c.f * (g ^ e)⁻¹ ∈ R'' := by
    rw [← div_eq_mul_inv]; exact hBR'' ((withGenerator c g).div_pow_mem_blowupChart e)
  have hX'' : ∀ x ∈ idealMul JJ (powAddDivisorIdeal JJ (h.D 0) e) R, x * (g ^ (e + 1))⁻¹ ∈ R'' := by
    intro x hx
    refine NormalizedBlowupProperties.mul_mem_of_mem_spanIn hRR'' ?_ hx
    rintro _ ⟨a, ha, b, hb', rfl⟩
    have e1 : a * b * (g ^ (e + 1))⁻¹ = (a * g⁻¹) * (b * (g ^ e)⁻¹) := by rw [pow_succ, mul_inv]; ring
    rw [e1]
    refine mul_mem ?_ ?_
    · rw [hJJ] at ha; exact NormalizedBlowupProperties.mul_mem_of_mem_spanIn hRR'' hsg'' ha
    · refine NormalizedBlowupProperties.mul_mem_of_mem_spanIn (S := idealPow JJ e R ∪ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (h.D 0) R) hRR'' ?_ hb'
      rintro y (hy | hy)
      · have hy' : y ∈ ((span R (JJ R)) ^ e : Submodule R K) := hy
        rw [hJJ] at hy'
        unfold spanIn at hy'
        rw [span_eq] at hy'
        exact mul_inv_pow_mem_of_mem_span_pow hRR'' hsg'' e hy'
      · rw [hD] at hy
        exact NormalizedBlowupProperties.mul_mem_of_mem_spanIn hRR'' (fun z hz => by rw [Set.mem_singleton_iff.1 hz]; exact hfg'') hy
  have hjgU : IsUnitIn R'' (j / g ^ (e + 1)) :=
    NormalizedBlowupProperties.isUnitIn_of_dominates hdR'' (by rw [div_eq_mul_inv]; exact hX'' j hj) hju
  have hNjR'' : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (Algebra.adjoin (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)
      ((R : Set K) ∪ (fun f => f / j) '' idealMul JJ (powAddDivisorIdeal JJ (h.D 0) e) R)) ≤ R'' := by
    refine NormalizedBlowupProperties.normalization_le hb (Algebra.adjoin_le (Set.union_subset hRR'' ?_)) hN''
    rintro _ ⟨x, hx, rfl⟩
    have hgp : g ^ (e + 1) ≠ 0 := pow_ne_zero _ hg0
    have e2 : x / j = (x * (g ^ (e + 1))⁻¹) * (j / g ^ (e + 1))⁻¹ := by
      field_simp
    show x / j ∈ R''
    rw [e2]; exact mul_mem (hX'' x hx) hjgU.2.2
  have hEq : R' = R'' := NormalizedBlowupProperties.eq_of_mem_spec_of_dominates hb (hb.mid hR' hNjR'' hdR''.1) le_rfl hdR''
  haveI : IsLocalRing R' := hb.loc_iff.1 hL'
  let P : Ideal ((withGenerator c g).blowupChart e) := (IsLocalRing.maximalIdeal R').comap (Subalgebra.inclusion hBR')
  have hP : P.IsPrime := Ideal.comap_isPrime (Subalgebra.inclusion hBR') (IsLocalRing.maximalIdeal R')
  have hPmem : ∀ x : (withGenerator c g).blowupChart e, x ∈ P ↔ ¬ IsUnitIn R' (x : K) := fun x => by
    show Subalgebra.inclusion hBR' x ∈ IsLocalRing.maximalIdeal R' ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact not_congr (hb.isU_iff (Subalgebra.inclusion hBR' x)).symm
  have huP : (withGenerator c g).quotientCoordinate e ∈ P := by
    rw [hPmem]
    intro hu
    have hu' : (c.f / g ^ e)⁻¹ ∈ R' := hu.2.2
    apply hfO.2
    refine ⟨hfO.1, hc.f0, ?_⟩
    have : c.f⁻¹ = (c.f / g ^ e)⁻¹ * (g ^ e)⁻¹ := by
      have : g ^ e ≠ 0 := pow_ne_zero _ hg0
      field_simp
    rw [this]
    exact mul_mem (hO hu') (by rw [← inv_pow]; exact pow_mem hgU.2.2 e)
  refine ⟨P, hP, huP, ⟨hAB hc.πA, ?_⟩, hEq ▸ hR''s, ?_⟩
  · rw [hPmem]
    intro hu
    apply hZ
    have h1 : c.π₀ ∈ pullback h.F.X h.F.π R' :=
      pullback_subset_of_dominates hdom (by rw [hc.πgen R hR]; exact NormalizedBlowupProperties.subset_spanIn R {c.π₀} (Set.mem_singleton _))
    have h2 : (⟨c.π₀⁻¹, hu.2.2⟩ : R') • c.π₀ ∈ (span R' {f | ∃ R₀ ∈ h.F.X, Dominates R' R₀ ∧ f ∈ h.F.π R₀}) :=
      Submodule.smul_mem _ _ h1
    have h3 : (⟨c.π₀⁻¹, hu.2.2⟩ : R') • c.π₀ = 1 := by
      show c.π₀⁻¹ * c.π₀ = 1
      exact inv_mul_cancel₀ hu.2.1
    rw [h3] at h2
    exact h2
  · have hChartLocLe : localizationAt ((withGenerator c g).blowupChart e) P ≤ R' := by
      refine Algebra.adjoin_le (Set.union_subset hBR' ?_)
      rintro _ ⟨b, hbP, rfl⟩
      rw [hPmem, not_not] at hbP
      exact hbP.2.2
    refine ⟨hChartLocLe, fun x hx => ⟨hChartLocLe hx.1, fun hxu => hx.2 ?_⟩⟩
    obtain ⟨a, ha, b, hbB, hbU, rfl⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalizationOf_localizationAt hP).2 _ hx.1
    have hbU' : IsUnitIn R' b := ⟨hChartLocLe hbU.1, hbU.2.1, hChartLocLe hbU.2.2⟩
    have haU : IsUnitIn R' a := by
      have e3 : a = (a / b) * b := by rw [div_mul_cancel₀ _ hbU.2.1]
      rw [e3]
      refine ⟨mul_mem hxu.1 hbU'.1, mul_ne_zero hxu.2.1 hbU'.2.1, ?_⟩
      rw [mul_inv]; exact mul_mem hxu.2.2 hbU'.2.2
    have haP : (⟨a, ha⟩ : (withGenerator c g).blowupChart e) ∉ P := by rw [hPmem, not_not]; exact haU
    have hainv : a⁻¹ ∈ localizationAt ((withGenerator c g).blowupChart e) P := Algebra.subset_adjoin (Or.inr ⟨⟨a, ha⟩, haP, rfl⟩)
    refine ⟨hx.1, hxu.2.1, ?_⟩
    rw [inv_div, div_eq_mul_inv]
    exact mul_mem hbU.1 hainv

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartDatumCover
