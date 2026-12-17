import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PrincipalComponentIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Submodule

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartDatumCover

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]

theorem divisorIdeal_divisors_zero_eq_of_offOtherComponents {h : ComponentSetting p K} {R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hoff : h.OffOtherComponents R) :
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (h.D 0) R = Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal {h.O} R := by
  ext x
  constructor
  · rintro ⟨hxR, hx⟩
    exact ⟨hxR, fun O' hO' hle => hx O' (Set.mem_singleton_iff.1 hO' ▸ h.hO) hle⟩
  · rintro ⟨hxR, hx⟩
    refine ⟨hxR, fun O' hO' hle => ?_⟩
    by_cases hne : O' = h.O
    · exact hx O' (Set.mem_singleton_iff.2 hne) hle
    · exact absurd hle (hoff O' hO' hne)

theorem existsLocalChartDatum_of_componentIdealPrincipal (hP : ComponentIdealPrincipal.{u} p) (hG : ExistsUnitInIdealAt.{u} p) : ExistsLocalChartDatum.{u} p := by
  intro K _ _ _ h _ j0 MM JJ H A hA hAW R hR hRO hRZ
  have hb := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p
  have hAR : A ≤ R := NormalizedBlowupProperties.le_of_mem_spec hR
  obtain ⟨f1, hf1A, hf1U, hoff⟩ := exists_isUnitIn_offOtherComponents H hA hAW hR hRO hRZ
  obtain ⟨f2, hf2A, hf2U, aO, haOA, hdivO⟩ := exists_isUnitIn_divisorIdeal_component_principal H hA hAW hR hRO hRZ hP
  obtain ⟨f3, hf3A, hf3U, π₀, hπA, hπg⟩ := exists_isUnitIn_pullback_boundaryIdeal_principal H hA hAW hR hRO hRZ
  have hds := fun i => exists_isUnitIn_divisorIdeal_divisors_principal H hA hAW hR hRO hRZ hP i
  choose f4 hf4A hf4U aS haSA hdivs using hds
  obtain ⟨S0, hS0f, hS0A, -, hS0⟩ := H.idl A hA hAW
  set b := f1 * f2 * f3 * ∏ i, f4 i with hbdef
  have hbA : b ∈ A := mul_mem (mul_mem (mul_mem hf1A hf2A) hf3A) (prod_mem fun i _ => hf4A i)
  have hbU : IsUnitIn R b := isUnitIn_mul (isUnitIn_mul (isUnitIn_mul hf1U hf2U) hf3U) (isUnitIn_prod _ _ fun i _ => hf4U i)
  have hu : ∀ R'' ∈ spec A, IsUnitIn R'' b →
      IsUnitIn R'' f1 ∧ IsUnitIn R'' f2 ∧ IsUnitIn R'' f3 ∧ ∀ i, IsUnitIn R'' (f4 i) := by
    intro R'' hR'' hbR
    have hA'' : A ≤ R'' := NormalizedBlowupProperties.le_of_mem_spec hR''
    have m1 := hA'' hf1A
    have m2 := hA'' hf2A
    have m3 := hA'' hf3A
    have m4 : (∏ i, f4 i) ∈ R'' := prod_mem fun i _ => hA'' (hf4A i)
    have u123 := isUnitIn_left_of_mul (mul_mem (mul_mem m1 m2) m3) m4 hbR
    have u4 := isUnitIn_right_of_mul (mul_mem (mul_mem m1 m2) m3) m4 hbR
    have u12 := isUnitIn_left_of_mul (mul_mem m1 m2) m3 u123
    exact ⟨isUnitIn_left_of_mul m1 m2 u12, isUnitIn_right_of_mul m1 m2 u12, isUnitIn_right_of_mul (mul_mem m1 m2) m3 u123,
      fun i => isUnitIn_of_prod Finset.univ f4 (fun j _ => hA'' (hf4A j)) u4 (Finset.mem_univ i)⟩
  have hspec : ∀ R'' ∈ spec (away A b), R'' ∈ spec A ∧ IsUnitIn R'' b := fun R'' h'' => by
    rw [(hb.away_chart hA hbA hbU.2.1).2] at h''
    exact h''
  have hAb : A ≤ away A b := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hRb : R ∈ spec (away A b) := by
    rw [(hb.away_chart hA hbA hbU.2.1).2]
    exact ⟨hR, hbU⟩
  have hbO : away A b ≤ h.O := (NormalizedBlowupProperties.le_of_mem_spec hRb).trans hRO
  have hOL : IsLocalSubalgebra h.O := isLocalSubalgebra_of_mem_divisors h.hO
  have haOJ : ∀ R'' ∈ spec (away A b), aO ∈ JJ R'' := by
    intro R'' h''
    obtain ⟨hR''A, hbR⟩ := hspec R'' h''
    obtain ⟨u1, u2, -, -⟩ := hu R'' hR''A hbR
    rw [H.jj R'' (hAW hR''A) (hoff R'' hR''A u1)]
    refine ⟨NormalizedBlowupProperties.le_of_mem_spec hR''A haOA, fun hle => ?_⟩
    have hmem : aO ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal {h.O} R'' := by
      rw [hdivO R'' hR''A u2]
      exact NormalizedBlowupProperties.subset_spanIn R'' {aO} (Set.mem_singleton _)
    have hN : aO ∈ nonUnitsIn h.O := hmem.2 h.O (Set.mem_singleton _) hle
    rw [(h.res.2 _).2 hN.2]
    exact Submodule.zero_mem _
  refine ⟨b, hbA, hbU.2.1, hbU, ⟨away A b, insert aO S0, aO, 1, π₀, aS⟩, rfl, ?_⟩
  have hchart := (hb.away_chart hA hbA hbU.2.1).1
  exact {
    chart := hchart
    noeth := (hb.chart hchart).1
    inWa := fun R'' h'' => hAW (hspec R'' h'').1
    leO := hbO
    off := fun R'' h'' => hoff R'' (hspec R'' h'').1 (hu R'' (hspec R'' h'').1 (hspec R'' h'').2).1
    sfin := hS0f.insert aO
    sA := Set.insert_subset (hAb haOA) (fun x hx => hAb (hS0A hx))
    fS := Set.mem_insert _ _
    f0 := by
      intro (h0 : aO = 0)
      obtain ⟨y, hy⟩ := ((h.dd.1 0).2 h.O h.hO).2.1.2.2
      obtain ⟨a, ha, d, hd, hd0, rfl⟩ := hA.2.1 y
      have hdN : d ∈ nonUnitsIn h.O := by
        refine ⟨hbO (hAb hd), fun hdU => hy ?_⟩
        rw [div_eq_mul_inv]
        exact mul_mem (hbO (hAb ha)) hdU.2.2
      have hdI : d ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal {h.O} R :=
        ⟨hAR hd, fun O' hO' _ => Set.mem_singleton_iff.1 hO' ▸ hdN⟩
      rw [hdivO R hR hf2U, h0] at hdI
      obtain ⟨r, hr⟩ := mem_span_singleton.1 hdI
      apply hd0
      rw [← hr, smul_zero]
    πA := hAb hπA
    fsA := fun i => hAb (haSA i)
    divO := fun R'' h'' => by
      obtain ⟨hR''A, hbR⟩ := hspec R'' h''
      obtain ⟨u1, u2, -, -⟩ := hu R'' hR''A hbR
      rw [divisorIdeal_divisors_zero_eq_of_offOtherComponents (hoff R'' hR''A u1)]
      exact hdivO R'' hR''A u2
    preJ := fun R'' h'' => by
      obtain ⟨hR''A, hbR⟩ := hspec R'' h''
      obtain ⟨u1, -, -, -⟩ := hu R'' hR''A hbR
      rw [← H.jj R'' (hAW hR''A) (hoff R'' hR''A u1), hS0 R'' hR''A]
      have haO : aO ∈ spanIn R'' S0 := by
        rw [← hS0 R'' hR''A]
        exact haOJ R'' h''
      unfold spanIn
      congr 1
      apply le_antisymm
      · exact span_mono (Set.subset_insert _ _)
      · rw [span_le]
        exact Set.insert_subset haO subset_span
    πgen := fun R'' h'' => by
      obtain ⟨hR''A, hbR⟩ := hspec R'' h''
      exact hπg R'' hR''A (hu R'' hR''A hbR).2.2.1
    divs := fun i R'' h'' => by
      obtain ⟨hR''A, hbR⟩ := hspec R'' h''
      exact hdivs i R'' hR''A ((hu R'' hR''A hbR).2.2.2 i)
    gex := by
      obtain ⟨x, hxJ, hxU⟩ := hG K h j0 MM JJ H R (hAW hR) hRO hRZ (hoff R hR hf1U)
      by_contra hno
      push_neg at hno
      have hSN : insert aO S0 ⊆ nonUnitsIn h.O := fun s hs =>
        ⟨hbO (Set.insert_subset (hAb haOA) (fun x hx => hAb (hS0A hx)) hs), hno s hs⟩
      rw [hS0 R hR] at hxJ
      have h1 : x ∈ spanIn h.O S0 := NormalizedBlowupProperties.spanIn_mono hRO hxJ
      have h2 : spanIn h.O S0 ⊆ spanIn h.O (nonUnitsIn h.O) :=
        span_mono (fun y hy => hSN (Set.mem_insert_of_mem _ hy))
      rw [hb.nonU_add hOL] at h2
      exact (h2 h1).2 hxU }

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartDatumCover
