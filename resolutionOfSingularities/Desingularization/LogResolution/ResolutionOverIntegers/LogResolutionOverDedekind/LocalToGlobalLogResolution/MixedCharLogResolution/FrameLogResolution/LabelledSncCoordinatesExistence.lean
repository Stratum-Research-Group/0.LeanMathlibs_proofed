import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ResidueSubalgebraUnits
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CompositeValuationRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LabelledSncCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueUnits

theorem primeDivisorOfEquationIsTraceCenter (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : PrimeDivisorOfEquationIsTraceCenter.{u} p := by
  intro K _ _ _ h _ j0 MM JJ hy hdis c hc T hT hZ hR1O hLoc _ gT πT fT hg hπ hf hpull hπ0 hf0 i x hxp hxd hxπ
  have hW' : IsNormalVariety (normalizedBlowup h.FH.X j0) := ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.normalizedBlowupProperties p).var h.FH.var hy.q.1).1
  have hIsPt : IsChartPoint T := by
    obtain ⟨A, hA, hTA, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties p).pt hW' hT
    exact ⟨A, hA, hTA⟩
  have : IsNoetherianRing (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.isNoetherianRing p
  have hx0 : (x : h.KH) ≠ 0 := fun e => hxp.ne_zero (Subtype.ext e)
  have hPx : (Ideal.span {x}).IsPrime := (Ideal.span_singleton_prime hxp.ne_zero).2 hxp
  have hdvr : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra (localizationAt T (Ideal.span {x})) := TraceRadical.isDVRSubalgebra_localizationAt_span_singleton hIsPt hx0 hPx
  set ξ := localizationAt T (Ideal.span {x}) with hξ
  have hTξ : T ≤ ξ := fun _ hz => Algebra.subset_adjoin (Or.inl hz)
  have hnonU : ∀ t : T, (t : h.KH) ∈ nonUnitsIn ξ → x ∣ t := fun t ht =>
    Ideal.mem_span_singleton.1 (TraceSnc.mem_of_not_isUnit_localizationAt _ ht.2)
  have hunit : ∀ t : T, ¬ x ∣ t → IsUnitIn ξ (t : h.KH) := by
    intro t ht
    have htP : t ∉ Ideal.span {x} := fun hm => ht (Ideal.mem_span_singleton.1 hm)
    have ht0 : (t : h.KH) ≠ 0 := fun e => ht (by rw [show t = 0 from Subtype.ext e]; exact dvd_zero x)
    exact ⟨hTξ t.2, ht0, Algebra.subset_adjoin (Or.inr ⟨t, htP, rfl⟩)⟩
  have hb := chartAxioms_of_isNoetherianRing (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)
  have hV : IsValuationSubalgebra (compositeValuationRing h.O h.ρ ξ) := isValuationSubalgebra_compositeValuationRing (mem_component_or_inv_mem h) h.res hdvr.1
  have hAT : ∀ a ∈ c.A, ∀ ha : a ∈ h.O, h.ρ ⟨a, ha⟩ ∈ T := fun a haA ha =>
    hLoc.1 (Subalgebra.mem_map.2 ⟨⟨a, ha⟩, c.chartRing_le_fractionChart haA, rfl⟩)
  have hAV : c.A ≤ compositeValuationRing h.O h.ρ ξ := fun a ha => ⟨hc.leO ha, hTξ (hAT a ha (hc.leO ha))⟩
  obtain ⟨R, ⟨hRA, hdR⟩, -⟩ := hb.centre (hb.val hV).1 hAV
  have hRW : R ∈ h.Wa := hc.inWa hRA
  have hRO : R ≤ h.O := hdR.1.trans (compositeValuationRing_le _)
  have hAR : c.A ≤ R := by
    obtain ⟨P, -, rfl⟩ := hRA
    exact fun _ hz => Algebra.subset_adjoin (Or.inl hz)
  have hRloc : IsLocalSubalgebra R := RestrictResidueMap.isLocalSubalgebra_of_mem (isNormalVariety_modelSpace h) hRW
  have hπO : c.π₀ ∈ h.O := hc.leO hc.πA
  have hπR : IsUnitIn R c.π₀ := isUnitIn_of_residue_isUnitIn h.res hdR (y := ⟨c.π₀, hπO⟩) (hAR hc.πA) (by rw [← hπ]; exact hunit πT hxπ)
  have h1pull : (1 : K) ∈ pullback h.F.X h.F.π R := by
    rw [hc.πgen R hRA]
    have e : (1 : K) = (⟨c.π₀⁻¹, hπR.2.2⟩ : R) • c.π₀ := by
      rw [Subalgebra.smul_def]; exact (inv_mul_cancel₀ hπR.2.1).symm
    rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hRX := (((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties p).var h.model).2.2.2.2.2 R).1 ⟨hRW, h1pull⟩
  have hHa : residueSubalgebra h.O h.ρ R ∈ h.closure := (CompositeValuationRing.mem_closure_iff h).2 ⟨c.A, hc.chart, hc.inWa, hc.leO, by
    obtain ⟨P, hP, rfl⟩ := hRA
    exact MonomialBlowupCenter.residueSubalgebra_localizationAt_mem_spec h.O h.ρ (fun z hz => (h.res.2 z).1 hz) c.A P hP hRO⟩
  have hmπ := MonomialBlowupCenter.residueMap_mem_boundaryIdealOnClosure h hRW hRO (f := c.π₀) (by rw [hc.πgen R hRA]; exact Submodule.subset_span rfl) hπO
  obtain ⟨-, n, hn⟩ := hy.cs1 _ hHa hmπ
  have hπOu : IsUnitIn h.O c.π₀ := ⟨hπO, hπR.2.1, hRO hπR.2.2⟩
  have hwR : (h.ρ ⟨c.π₀, hπO⟩)⁻¹ ∈ residueSubalgebra h.O h.ρ R := by
    rw [← residueMap_inv hπOu]; exact residueMap_mem_residueSubalgebra _ hπR.2.2
  have hne : h.ρ ⟨c.π₀, hπO⟩ ≠ 0 := residueMap_ne_zero_of_isUnitIn h.res hπOu
  have hone : (1 : h.KH) ∈ h.blowupCenterIdeal MM (residueSubalgebra h.O h.ρ R) := by
    apply MonomialBlowupCenter.spanIn_blowupCenterIdeal_subset h MM
    have e : (1 : h.KH) = (⟨((h.ρ ⟨c.π₀, hπO⟩)⁻¹) ^ n, pow_mem hwR n⟩ : residueSubalgebra h.O h.ρ R) • (h.ρ ⟨c.π₀, hπO⟩) ^ n := by
      rw [Subalgebra.smul_def]; show (1 : h.KH) = _ * _
      rw [← mul_pow, inv_mul_cancel₀ hne, one_pow]
    rw [e]; exact Submodule.smul_mem _ _ hn
  have h1S : (1 : K) ∈ spanIn R c.S := by
    rw [← hc.preJ R hRA]
    refine ⟨R.one_mem, fun hRO' => ?_⟩
    have e1 : (⟨1, hRO' R.one_mem⟩ : h.O) = 1 := rfl
    rw [e1, map_one]; exact hone
  obtain ⟨s, hsS, hsU⟩ : ∃ s ∈ c.S, IsUnitIn R s := by
    by_contra hno
    push Not at hno
    have h1n := RadicalBoundaryBlowupChart.spanIn_subset_nonUnitsIn hb hRloc (S := c.S) (fun s hs => ⟨hAR (hc.sA hs), hno s hs⟩) h1S
    exact h1n.2 ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
  have hgO : c.g ∈ h.O := hc.leO hc.unitGenerator_mem_chartRing
  have hsO : s ∈ h.O := hc.leO (hc.sA hsS)
  have hsg1 : s / c.g ∈ c.fractionChart := Algebra.subset_adjoin (Or.inr ⟨s, hsS, rfl⟩)
  have hsgO : s / c.g ∈ h.O := hR1O hsg1
  have hsgT : h.ρ ⟨s / c.g, hsgO⟩ ∈ T := hLoc.1 (residueMap_mem_residueSubalgebra _ hsg1)
  have hg0 : h.ρ ⟨c.g, hgO⟩ ≠ 0 := hc.gunit hgO
  have hmul : h.ρ ⟨s / c.g, hsgO⟩ * h.ρ ⟨c.g, hgO⟩ = h.ρ ⟨s, hsO⟩ := by
    rw [← map_mul]; congr 1; apply Subtype.ext
    show s / c.g * c.g = s
    field_simp [hc.g0]
  have hsξ := residue_isUnitIn_of_isUnitIn h.res hdR (y := ⟨s, hsO⟩) hsU
  have ha0 : h.ρ ⟨s / c.g, hsgO⟩ ≠ 0 := fun e => hsξ.2.1 (by rw [← hmul, e, zero_mul])
  have hgξ : IsUnitIn ξ (h.ρ ⟨c.g, hgO⟩) := by
    refine ⟨hTξ (hAT _ hc.unitGenerator_mem_chartRing hgO), hg0, ?_⟩
    have e : (h.ρ ⟨c.g, hgO⟩)⁻¹ = h.ρ ⟨s / c.g, hsgO⟩ * (h.ρ ⟨s, hsO⟩)⁻¹ := by
      rw [← hmul, mul_inv, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
    rw [e]; exact ξ.mul_mem (hTξ hsgT) hsξ.2.2
  have hgR : IsUnitIn R c.g := isUnitIn_of_residue_isUnitIn h.res hdR (y := ⟨c.g, hgO⟩) (hAR hc.unitGenerator_mem_chartRing) hgξ
  have hR1R : c.fractionChart ≤ R := by
    show Algebra.adjoin _ _ ≤ R
    refine Algebra.adjoin_le ?_
    rintro z (hz | ⟨s', hs', rfl⟩)
    · exact hAR hz
    · show s' / c.g ∈ R
      rw [div_eq_mul_inv]; exact R.mul_mem (hAR (hc.sA hs')) hgR.2.2
  have hTR : ∀ t : T, (t : h.KH) ∈ residueSubalgebra h.O h.ρ R := by
    intro t
    obtain ⟨a, ha, b, hb', hbu, e⟩ := hLoc.2 t t.2
    have hbi := inv_mem_residueSubalgebra_of_isUnitIn h.res hdR (residueSubalgebra_mono hR1R hb') ⟨hTξ hbu.1, hbu.2.1, hTξ hbu.2.2⟩
    rw [e, div_eq_mul_inv]; exact Subalgebra.mul_mem _ (residueSubalgebra_mono hR1R ha) hbi
  have hξR : ξ ≤ residueSubalgebra h.O h.ρ R := by
    refine Algebra.adjoin_le ?_
    rintro z (hz | ⟨t, htP, rfl⟩)
    · exact hTR ⟨z, hz⟩
    · exact inv_mem_residueSubalgebra_of_isUnitIn h.res hdR (hTR t) (hunit t (fun hd => htP (Ideal.mem_span_singleton.2 hd)))
  have hRξ : residueSubalgebra h.O h.ρ R ≤ ξ := fun z hz => by
    obtain ⟨y, hy', rfl⟩ := mem_residueSubalgebra_iff.1 hz
    exact (hdR.1 hy').2
  have heq : residueSubalgebra h.O h.ρ R = ξ := le_antisymm hRξ hξR
  have hnf : ¬ IsUnitIn ξ (fT i : h.KH) := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ExtendByClosureIsCoherent.not_isUnitIn_localizationAt_of_mem hPx (Ideal.mem_span_singleton.2 hxd)
  have hfsO : c.fs i ∈ h.O := hc.leO (hc.fsA i)
  have hfsU : ¬ IsUnitIn R (c.fs i) := fun hu => hnf (by rw [hf i]; exact residue_isUnitIn_of_isUnitIn h.res hdR (y := ⟨c.fs i, hfsO⟩) hu)
  obtain ⟨O', ⟨hO'D, hne'⟩, hRO'⟩ : ∃ O' ∈ h.D i.succ \ {h.O}, R ≤ O' := by
    by_contra hno
    push Not at hno
    have h1 : (1 : K) ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (h.D i.succ \ {h.O}) R :=
      ⟨R.one_mem, fun O' hO' hR => absurd hR (hno O' hO')⟩
    rw [hc.divs i R hRA] at h1
    exact hfsU (ShrunkChartStrata.isUnitIn_of_one_mem_spanIn (hAR (hc.fsA i)) h1)
  exact ⟨ξ, ⟨R, hRX.1, hRX.2, hRO, ⟨O', hO'D, hne', hRO'⟩, heq.symm, hdvr⟩, hTξ, hnonU⟩

theorem existsLabelledSncCoordinates (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : ExistsLabelledSncCoordinates.{u} p := existsLabelledSncCoordinates_of_primeDivisorOfEquationIsTraceCenter p (primeDivisorOfEquationIsTraceCenter p)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
