import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.UnitMulMonomialMap
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CompositeValuationRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RestrictResidueMap

section
variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
variable (h : ComponentSetting p K) [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH]

theorem mem_modelSpace_of_one_mem_boundaryIdeal {R0 : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hX : R0 ∈ h.F.X) (h1 : (1 : K) ∈ h.F.π R0) : R0 ∈ h.Wa :=
  ((((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.blowupModelProperties p).var h.model).2.2.2.2.2 R0).2 ⟨hX, h1⟩).1

theorem mem_modelSpace_of_mem_divisors {j : Fin (h.m + 1)} {O' : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hO' : O' ∈ h.D j) :
    O' ∈ h.Wa ∧ IsValuationSubalgebra O' ∧ IsNoetherianRing O' := by
  have hd := (h.dd.1 j).2 O' hO'
  exact ⟨mem_modelSpace_of_one_mem_boundaryIdeal h hd.1 hd.2.2, hd.2.1.1, hd.2.1.2.1⟩

theorem isUnitIn_component_of_pullback_eq_span {R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hRW : R ∈ h.Wa) (hRO : R ≤ h.O) {g : K}
    (hg : pullback h.F.X h.F.π R = spanIn R {g}) : IsUnitIn h.O g := by
  obtain ⟨hOW, hvalO, -⟩ := mem_modelSpace_of_mem_divisors h h.hO
  obtain ⟨A, hA, hRA, hAW⟩ := exists_isNormalAffineChart_of_mem (isNormalVariety_modelSpace h) hRW
  have hOA : h.O ∈ spec A := mem_spec_of_isValuationSubalgebra (isNormalVariety_modelSpace h) hAW hOW hvalO ((le_of_mem_spec hRA).trans hRO)
  obtain ⟨Sg, -, hSgA, -, hsp⟩ := isCoherentIdeal_pullback_modelSpace h A hA hAW
  have hdO := (h.dd.1 0).2 h.O h.hO
  have h1 : (1 : K) ∈ pullback h.F.X h.F.π h.O := Submodule.subset_span ⟨h.O, hdO.1, ⟨le_rfl, subset_rfl⟩, hdO.2.2⟩
  rw [hsp h.O hOA] at h1
  have hRg : spanIn R Sg = spanIn R {g} := by rw [← hsp R hRA, hg]
  have hsub : Sg ⊆ spanIn h.O {g} := by
    intro s hs
    have hs' : s ∈ spanIn R {g} := by rw [← hRg]; exact Submodule.subset_span hs
    obtain ⟨r, hr, e⟩ := mem_spanIn_singleton_iff.1 hs'
    exact mem_spanIn_singleton_iff.2 ⟨r, hRO hr, e⟩
  have h1' : (1 : K) ∈ spanIn h.O {g} := by
    have : Submodule.span h.O Sg ≤ Submodule.span h.O (spanIn h.O {g}) := Submodule.span_mono hsub
    rw [spanIn, Submodule.span_span_of_tower] at *
    have h2 := this h1
    simpa [spanIn, Submodule.span_eq] using h2
  obtain ⟨o, ho, e⟩ := mem_spanIn_singleton_iff.1 h1'
  have hg0 : g ≠ 0 := by rintro rfl; rw [mul_zero] at e; exact one_ne_zero e
  have hgR : g ∈ R := MonomialBlowupCenter.pullback_boundaryIdeal_subset h.F R (by rw [hg]; exact Submodule.subset_span rfl)
  refine ⟨hRO hgR, hg0, ?_⟩
  rw [← eq_inv_of_mul_eq_one_left e.symm]; exact ho

theorem exists_boundaryEquation_mem_nonUnits_of_traceDivisors {R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hRW : R ∈ h.Wa) (hRO : R ≤ h.O)
    {πR : Set K} (C : LogCoordinates R πR) (hS : IsPositiveOrthant C) (hπR : πR = Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback h.F.X h.F.π) h.D R) (i : Fin C.r)
    (hiff : ∀ z ∈ R, z ∈ nonUnitsIn h.O ↔ z ∈ spanIn R {C.boundaryEquation i}) (hcen : ∀ t ∈ h.O, ∃ s ∈ R, IsUnitIn h.O s ∧ s * t ∈ R)
    {j : Fin h.m} {T : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} (hT : T ∈ traceDivisors h.F h.D h.O h.ρ j)
    (hST : residueSubalgebra h.O h.ρ R ≤ T) : ∃ l, l ≠ i ∧ ∃ hx : C.boundaryEquation l ∈ h.O, h.ρ ⟨C.boundaryEquation l, hx⟩ ∈ nonUnitsIn T := by
  have hb := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.specAxioms_of_isNoetherianRing (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)
  obtain ⟨R', hR'X, h1R', hR'O, ⟨O', hO'D, hne, hR'O'⟩, rfl, hdvr⟩ := hT
  have hV : IsValuationSubalgebra (compositeValuationRing h.O h.ρ (residueSubalgebra h.O h.ρ R')) := isValuationSubalgebra_compositeValuationRing (mem_component_or_inv_mem h) h.res hdvr.1
  have hR'W := mem_modelSpace_of_one_mem_boundaryIdeal h hR'X h1R'
  have hd' := dominates_compositeValuationRing h.res hR'O (isLocalSubalgebra_of_mem (isNormalVariety_modelSpace h) hR'W)
  obtain ⟨A, hA, hRA, hAW⟩ := exists_isNormalAffineChart_of_mem (isNormalVariety_modelSpace h) hRW
  have hRV : R ≤ compositeValuationRing h.O h.ρ (residueSubalgebra h.O h.ρ R') := le_compositeValuationRing hRO hST
  obtain ⟨c, ⟨hc, hdc⟩, -⟩ := hb.centre (hb.val hV).1 ((le_of_mem_spec hRA).trans hRV)
  have hcR' : c = R' := (isNormalVariety_modelSpace h).2 c (hAW hc) R' hR'W _ hV hdc hd'
  have hRR' : R ≤ R' := hcR' ▸ le_center_of_dominates hRA hc hRV hdc
  have hRO' : R ≤ O' := hRR'.trans hR'O'
  obtain ⟨hO'W, hvalO', hnO'⟩ := mem_modelSpace_of_mem_divisors h hO'D
  haveI := hnO'
  obtain ⟨l, hlO', hiffl, hcenO'⟩ := exists_boundaryEquation_center_of_le (isNormalVariety_modelSpace h) hRW C hS hO'W hvalO' hRO'
    (hπR ▸ spanIn_boundaryIdealWithDivisors_subset_nonUnitsIn hRO' hvalO' hO'D (MonomialBlowupCenter.pullback_boundaryIdeal_subset h.F R))
  refine ⟨l, ?_, ?_⟩
  · rintro rfl
    apply hne
    apply le_antisymm
    · exact le_of_forall_mem_nonUnitsIn hRO hcenO' (fun z hz hzO => (hiffl z hz).2 ((hiff z hz).1 hzO))
    · exact le_of_forall_mem_nonUnitsIn hRO' hcen (fun z hz hzO' => (hiff z hz).2 ((hiffl z hz).1 hzO'))
  · have hxR : C.boundaryEquation l ∈ R := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.boundaryEquation_mem C hS l
    have hxnu : C.boundaryEquation l ∈ nonUnitsIn R' := ⟨hRR' hxR, fun hu => hlO'.2 ⟨hR'O' hu.1, hu.2.1, hR'O' hu.2.2⟩⟩
    exact exists_residueMap_mem_nonUnitsIn h.res (hd'.2 hxnu)

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RestrictResidueMap
