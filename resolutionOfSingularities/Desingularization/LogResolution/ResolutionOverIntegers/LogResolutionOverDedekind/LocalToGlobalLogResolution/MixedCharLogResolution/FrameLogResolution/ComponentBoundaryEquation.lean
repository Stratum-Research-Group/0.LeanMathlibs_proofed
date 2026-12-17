import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ProjectiveChartNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.CoherentPullbackAlong
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.DVRSubalgebraLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.DropCoordinateSnc
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.TraceRadical

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem exists_component_nonUnitsIn_eq_span_boundaryEquation {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
    (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) {m : ℕ} {D : Fin (m + 1) → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)} (hD : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F D)
    {R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hRX : R ∈ F.X) (hR1 : (1 : K) ∈ F.π R)
    (C : LogCoordinates R (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors F.π D R)) (hC : IsPositiveOrthant C) (j : Fin C.r) :
    ∃ k, ∃ O' ∈ D k, R ≤ O' ∧
      ∀ f : R, (f : K) ∈ nonUnitsIn O' ↔ f ∈ Ideal.span {(⟨C.boundaryEquation j, boundaryEquation_mem C hC j⟩ : R)} := by
  have hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms p
  have hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalVarietyAxioms (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties p
  obtain ⟨A, hA, hRA, -⟩ := hv.pt F.var hRX
  have hpt : IsChartPoint R := ⟨A, hA, hRA⟩
  have : IsLocalRing R := isLocalRing_of_isChartPoint hpt
  have : IsNoetherianRing R := isNoetherianRing_of_isChartPoint hpt
  have hx := boundaryEquation_mem C hC
  have hcen : ∀ {k : Fin (m + 1)} {O' : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}, O' ∈ D k → R ≤ O' → ∃ c, C.boundaryEquation c ∈ nonUnitsIn O' ∧
      ∀ f : R, (f : K) ∈ nonUnitsIn O' ↔ f ∈ Ideal.span {(⟨C.boundaryEquation c, hx c⟩ : R)} := by
    intro k O' hO' hRO'
    obtain ⟨hO'X, hO'DVR, -⟩ := (hD.1 k).2 O' hO'
    have hO'R : O' ∈ spec R := (hv.gen F.var hRX).2 ⟨hO'X, hRO'⟩
    exact exists_nonUnitsIn_iff_mem_span_boundaryEquation C hC hRO' ((hb.spec_iff).1 hO'R).2 hO'DVR.1
      (spanIn_boundaryIdealWithDivisors_subset_nonUnitsIn p F D hRX hO' hRO' ((hb.spec_iff).1 hO'R).1)
  classical
  let Sc : Finset (Fin C.r) := Finset.univ.filter (fun c => ∃ k, ∃ O' ∈ D k, R ≤ O' ∧ C.boundaryEquation c ∈ nonUnitsIn O')
  have hpr := SncCoordinateDrop.isPrimeElementIn_boundaryEquation hpt C hC j
  have hxj := SncCoordinateDrop.boundaryEquation_mem_nonUnitsIn hpt C hC j
  have hjS : j ∈ Sc := by
    by_contra hj
    have hgR : (∏ c ∈ Sc, C.boundaryEquation c) ∈ R := Subalgebra.prod_mem _ fun c _ => hx c
    have hgI : (∏ c ∈ Sc, C.boundaryEquation c) ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal D R := by
      refine ⟨hgR, fun O' hO' hRO' => ?_⟩
      obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hO'
      obtain ⟨c, hc, -⟩ := hcen hk hRO'
      have hcS : c ∈ Sc := Finset.mem_filter.2 ⟨Finset.mem_univ _, k, O', hk, hRO', hc⟩
      rw [← Finset.mul_prod_erase Sc _ hcS]
      exact mul_mem_nonUnitsIn hc (Subalgebra.prod_mem _ fun c _ => hRO' (hx c))
    have hgB : (∏ c ∈ Sc, C.boundaryEquation c) ∈ radicalIn R (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors F.π D R) := ⟨hgR, 1, by
      rw [pow_one]
      exact Submodule.subset_span (Submodule.subset_span ⟨1, hR1, _, hgI, (one_mul _).symm⟩)⟩
    obtain ⟨b₀, hb₀, hrad⟩ := SncCoordinateDrop.exists_radicalIn_eq_prod_boundaryEquation_pow C hC
    rw [hrad] at hgB
    obtain ⟨-, n, hn⟩ := hgB
    have hn' : (∏ c ∈ Sc, C.boundaryEquation c) ^ n ∈ spanIn R {C.boundaryEquation j} :=
      SncCoordinateDrop.mem_spanIn_singleton_trans (SncCoordinateDrop.prod_pow_mem_spanIn_singleton hx b₀ (hb₀ j)) hn
    have hgj := SncCoordinateDrop.mem_spanIn_singleton_of_pow_mem hpr hxj hgR n hn'
    refine SncCoordinateDrop.prod_notMem_spanIn_singleton hpr hxj Sc _ (fun c _ => hx c) (fun c hc => ?_) hgj
    refine SncCoordinateDrop.boundaryEquation_notMem_spanIn hpt C hC ?_
    rintro rfl
    exact hj hc
  obtain ⟨-, k, O', hO', hRO', hxjO⟩ := Finset.mem_filter.1 hjS
  obtain ⟨c, -, hkc⟩ := hcen hO' hRO'
  have hcj : c = j := by
    by_contra hne
    have h1 := (hkc ⟨C.boundaryEquation j, hx j⟩).1 hxjO
    rw [mem_span_singleton_iff_mem_spanIn] at h1
    exact SncCoordinateDrop.boundaryEquation_notMem_spanIn hpt C hC (Ne.symm hne) h1
  subst hcj
  exact ⟨k, O', hO', hRO', hkc⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.TraceRadical
