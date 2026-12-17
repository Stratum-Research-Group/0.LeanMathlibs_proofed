import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.EquationNotVanishingAlongOtherTraces
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CompositeValuationRing Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RestrictResidueMap IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LabelledSncCoordinates

theorem sub_mul_not_mem_maximalIdeal_sq {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] {r c : ℕ}
    (f : Fin r ⊕ Fin c → B) (hf : ∀ j, f j ∈ maximalIdeal B) (hspan : Ideal.span (Set.range f) = maximalIdeal B)
    (hdim : ringKrullDim B = ((r + c : ℕ) : WithBot ℕ∞)) {a b : Fin r} (hab : a ≠ b) (s : B) :
    f (Sum.inl a) - s * f (Sum.inl b) ∉ maximalIdeal B ^ 2 := by
  classical
  intro hmem
  have hli := MonomialDegreeIdeal.linearIndependent_toCotangent f hf hspan hdim
  have hne : (Sum.inl a : Fin r ⊕ Fin c) ≠ Sum.inl b := fun h => hab (Sum.inl_injective h)
  have hz := (Ideal.toCotangent_eq_zero (maximalIdeal B)
    ⟨_, sub_mem (hf (Sum.inl a)) (Ideal.mul_mem_left _ s (hf (Sum.inl b)))⟩).2 hmem
  have h0 : (1 : ResidueField B) • (maximalIdeal B).toCotangent ⟨f (Sum.inl a), hf _⟩ +
      (-(algebraMap B (ResidueField B) s)) • (maximalIdeal B).toCotangent ⟨f (Sum.inl b), hf _⟩ = 0 := by
    rw [one_smul, neg_smul, algebraMap_smul, ← sub_eq_add_neg, ← hz, ← map_smul, ← map_sub]
    rfl
  have := (linearIndependent_iff'.1 hli) {Sum.inl a, Sum.inl b}
    (fun j => if j = Sum.inl a then 1 else -(algebraMap B (ResidueField B) s))
    (by rw [Finset.sum_pair hne]; simp only [if_pos rfl, if_neg hne.symm]; exact h0) (Sum.inl a) (by simp)
  simp at this

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LabelledSncCoordinates

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LabelledSncCoordinates

set_option maxHeartbeats 1600000 in
theorem equationOrderOneAlongOwnTrace (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : EquationOrderOneAlongOwnTrace.{u} p := by
  intro K _ _ _ h _ j0 MM JJ hy hdis c hc T hT hZ hR1O hLoc _ gT πT fT hg hπ hf hpull hπ0 hf0 i S hS hTS a ha b hb
    hab
  have hb0 := chartAxioms_of_isNoetherianRing (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)
  obtain ⟨R', hR'X, h1R', hR'O, ⟨O', hO'D, hne, hR'O'⟩, rfl, hdvr⟩ := hS
  have hAT : ∀ a ∈ c.A, ∀ ha : a ∈ h.O, h.ρ ⟨a, ha⟩ ∈ T := fun a haA ha =>
    hLoc.1 (Subalgebra.mem_map.2 ⟨⟨a, ha⟩, c.chartRing_le_fractionChart haA, rfl⟩)
  have hV : IsValuationSubalgebra (compositeValuationRing h.O h.ρ (residueSubalgebra h.O h.ρ R')) := isValuationSubalgebra_compositeValuationRing (mem_component_or_inv_mem h) h.res hdvr.1
  have hR'W := mem_modelSpace_of_one_mem_boundaryIdeal h hR'X h1R'
  have hd' := dominates_compositeValuationRing h.res hR'O (isLocalSubalgebra_of_mem (isNormalVariety_modelSpace h) hR'W)
  have hAV : c.A ≤ compositeValuationRing h.O h.ρ (residueSubalgebra h.O h.ρ R') := fun a ha => ⟨hc.leO ha, hTS (hAT a ha (hc.leO ha))⟩
  obtain ⟨cc, ⟨hcc, hdc⟩, -⟩ := hb0.centre (hb0.val hV).1 hAV
  have hccR' : cc = R' := (isNormalVariety_modelSpace h).2 cc (hc.inWa hcc) R' hR'W _ hV hdc hd'
  subst hccR'
  obtain ⟨⟨C, hS⟩, hsub⟩ := h.dd.2 cc hR'X h1R'
  have hπR : h.F.π cc ⊆ cc := by
    obtain ⟨A1, hA1, hRA1, hA1X⟩ := exists_isNormalAffineChart_of_mem h.F.var hR'X
    obtain ⟨S1, -, hS1A, -, hsp⟩ := h.F.idl A1 hA1 hA1X
    rw [hsp cc hRA1]
    exact spanIn_subset_of_subset (hS1A.trans (le_of_mem_spec hRA1))
  obtain ⟨hOW, hvalO, hnO⟩ := mem_modelSpace_of_mem_divisors h h.hO
  obtain ⟨hO'W, hvalO', hnO'⟩ := mem_modelSpace_of_mem_divisors h hO'D
  obtain ⟨l0, -, hiff0, hcen0⟩ := exists_boundaryEquation_center_of_le (isNormalVariety_modelSpace h) hR'W C hS hOW hvalO hR'O (spanIn_boundaryIdealWithDivisors_subset_nonUnitsIn hR'O hvalO h.hO hπR)
  obtain ⟨l1, -, hiff1, hcen1⟩ := exists_boundaryEquation_center_of_le (isNormalVariety_modelSpace h) hR'W C hS hO'W hvalO' hR'O' (spanIn_boundaryIdealWithDivisors_subset_nonUnitsIn hR'O' hvalO' hO'D hπR)
  have hd01 : l0 ≠ l1 := by
    rintro rfl
    apply hne
    exact le_antisymm
      (le_of_forall_mem_nonUnitsIn hR'O hcen1 (fun z hz hzO => (hiff1 z hz).2 ((hiff0 z hz).1 hzO)))
      (le_of_forall_mem_nonUnitsIn hR'O' hcen0 (fun z hz hzO' => (hiff0 z hz).2 ((hiff1 z hz).1 hzO')))
  have hxm := MonomialDegreeIdeal.boundaryEquation_mem C hS
  have hxI : C.boundaryEquation l1 ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (h.D i.succ \ {h.O}) cc := by
    refine ⟨hxm l1, fun O3 hO3 hle => ?_⟩
    have h3 : O3 = O' := hsub i.succ ⟨hO3.1, hle⟩ ⟨hO'D, hR'O'⟩
    rw [h3]
    exact (hiff1 _ (hxm l1)).2 (Submodule.subset_span rfl)
  rw [hc.divs i cc hcc] at hxI
  obtain ⟨r', hr', hx⟩ := mem_spanIn_singleton_iff.1 hxI
  obtain ⟨chart, hA0, hRA0, -⟩ := exists_isNormalAffineChart_of_mem (isNormalVariety_modelSpace h) hR'W
  have hpt : IsChartPoint cc := ⟨chart, hA0, hRA0⟩
  have := MonomialDegreeIdeal.isLocalRing_of_isChartPoint hpt
  have := MonomialDegreeIdeal.isNoetherianRing_of_isChartPoint hpt
  have hf' := MonomialDegreeIdeal.maximalIdealGenerators_mem_maximalIdeal C hS
  have hspan := MonomialDegreeIdeal.span_maximalIdealGenerators C hS
  have hker := ker_restrictResidueMap_eq_span h hR'O C hS l0 hiff0
  have hsurj := restrictResidueMap_surjective h.ρ hR'O
  set f := MonomialDegreeIdeal.maximalIdealGenerators C hxm with hfdef
  set φ := restrictResidueMap h.ρ hR'O with hφdef
  have hr'S : h.ρ ⟨r', hR'O hr'⟩ ∈ residueSubalgebra h.O h.ρ cc := residueMap_mem_residueSubalgebra (ρ := h.ρ) ⟨r', hR'O hr'⟩ hr'
  have ha2 : h.ρ ⟨r', hR'O hr'⟩ * a ∈ nonUnitsIn (residueSubalgebra h.O h.ρ cc) := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LabelledSncCoordinates.mul_mem_nonUnitsIn hr'S ha
  obtain ⟨a', ha'⟩ := hsurj ⟨_, ha2.1⟩
  obtain ⟨b', hb'⟩ := hsurj ⟨b, hb.1⟩
  have hm : ∀ (z : cc) (w : h.KH) (hw : w ∈ nonUnitsIn (residueSubalgebra h.O h.ρ cc)), φ z = ⟨w, hw.1⟩ → z ∈ maximalIdeal cc := by
    intro z w hw hz
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    apply hw.2
    have h2 := hu.map φ
    rw [hz] at h2
    exact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.isUnitIn_coe_iff (⟨w, hw.1⟩ : residueSubalgebra h.O h.ρ cc)).2 h2
  have ha'm := hm a' _ ha2 ha'
  have hb'm := hm b' _ hb hb'
  have hfs : h.ρ ⟨c.fs i, hc.leO (hc.fsA i)⟩ = a * b := by rw [← hf i]; exact hab
  have hkerm : f (Sum.inl l1) - a' * b' ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker, map_sub, map_mul, ha', hb']
    apply Subtype.ext
    have e1 : ((φ (f (Sum.inl l1)) : residueSubalgebra h.O h.ρ cc) : h.KH) = h.ρ ⟨r', hR'O hr'⟩ * (a * b) := by
      rw [hφdef, coe_restrictResidueMap, ← hfs, ← map_mul]
      congr 1
      exact Subtype.ext hx
    change ((φ (f (Sum.inl l1)) : residueSubalgebra h.O h.ρ cc) : h.KH) - h.ρ ⟨r', hR'O hr'⟩ * a * b = 0
    rw [e1]
    ring
  rw [hker] at hkerm
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hkerm
  apply sub_mul_not_mem_maximalIdeal_sq f hf' hspan C.dim (Ne.symm hd01) t
  have e2 : f (Sum.inl l1) - t * f (Sum.inl l0) = a' * b' := by rw [ht]; ring
  rw [e2, pow_two]
  exact Ideal.mul_mem_mul ha'm hb'm

theorem existsLabelledSncCoordinates_of_zeroLocusEquationSubsetBoundaryUnionTrace (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] (hV : ZeroLocusEquationSubsetBoundaryUnionTrace.{u} p) : ExistsLabelledSncCoordinates.{u} p :=
  existsLabelledSncCoordinates_of_zeroLocus_orderOne p hV (equationOrderOneAlongOwnTrace p)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
