import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.EquationVanishingAlongTrace
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.RestrictResidueMap
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CompositeValuationRing Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RestrictResidueMap IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LabelledSncCoordinates

theorem spanIn_subset_of_subset {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K} {S : Set K}
    (hS : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  refine Submodule.span_induction (p := fun x _ => x ∈ R) (fun y hy => hS hy) R.zero_mem
    (fun _ _ _ _ => R.add_mem) (fun a _ _ h => ?_) hx
  rw [Subalgebra.smul_def]
  exact R.mul_mem a.2 h

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LabelledSncCoordinates

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LabelledSncCoordinates

set_option maxHeartbeats 1600000 in
theorem equationNotVanishingAlongOtherTraces (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : EquationNotVanishingAlongOtherTraces.{u} p := by
  intro K _ _ _ h _ j0 MM JJ hy hdis c hc T hT hZ hR1O hLoc _ gT πT fT hg hπ hf hpull hπ0 hf0 i j hji S hS hTS hnu
  have hb := chartAxioms_of_isNoetherianRing (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)
  obtain ⟨R', hR'X, h1R', hR'O, ⟨O'', hO''D, hne'', hR'O''⟩, rfl, hdvr⟩ := hS
  have hAT : ∀ a ∈ c.A, ∀ ha : a ∈ h.O, h.ρ ⟨a, ha⟩ ∈ T := fun a haA ha =>
    hLoc.1 (Subalgebra.mem_map.2 ⟨⟨a, ha⟩, c.chartRing_le_fractionChart haA, rfl⟩)
  have hV : IsValuationSubalgebra (compositeValuationRing h.O h.ρ (residueSubalgebra h.O h.ρ R')) := isValuationSubalgebra_compositeValuationRing (mem_component_or_inv_mem h) h.res hdvr.1
  have hR'W := mem_modelSpace_of_one_mem_boundaryIdeal h hR'X h1R'
  have hd' := dominates_compositeValuationRing h.res hR'O (isLocalSubalgebra_of_mem (isNormalVariety_modelSpace h) hR'W)
  have hAV : c.A ≤ compositeValuationRing h.O h.ρ (residueSubalgebra h.O h.ρ R') := fun a ha => ⟨hc.leO ha, hTS (hAT a ha (hc.leO ha))⟩
  obtain ⟨cc, ⟨hcc, hdc⟩, -⟩ := hb.centre (hb.val hV).1 hAV
  have hccR' : cc = R' := (isNormalVariety_modelSpace h).2 cc (hc.inWa hcc) R' hR'W _ hV hdc hd'
  subst hccR'
  have hfsO : c.fs i ∈ h.O := hc.leO (hc.fsA i)
  have hfsR : c.fs i ∈ cc := le_of_mem_spec hcc (hc.fsA i)
  have hfsnu : ¬ IsUnitIn cc (c.fs i) := by
    intro hu
    apply hnu.2
    rw [hf i]
    have hinvO : (c.fs i)⁻¹ ∈ h.O := hR'O hu.2.2
    have hprod : h.ρ ⟨c.fs i, hfsO⟩ * h.ρ ⟨(c.fs i)⁻¹, hinvO⟩ = 1 := by
      rw [← map_mul, ← map_one h.ρ]
      congr 1
      exact Subtype.ext (mul_inv_cancel₀ hu.2.1)
    refine ⟨residueMap_mem_residueSubalgebra (ρ := h.ρ) ⟨c.fs i, hfsO⟩ hfsR, fun h0 => ?_, ?_⟩
    · rw [h0, zero_mul] at hprod
      exact zero_ne_one hprod
    · rw [inv_eq_of_mul_eq_one_right hprod]
      exact residueMap_mem_residueSubalgebra (ρ := h.ρ) ⟨_, hinvO⟩ hu.2.2
  obtain ⟨O', hO'D, hO'R⟩ : ∃ O' ∈ h.D i.succ \ {h.O}, cc ≤ O' := by
    by_contra hno
    push Not at hno
    have h1 : (1 : K) ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (h.D i.succ \ {h.O}) cc :=
      ⟨one_mem _, fun O' hO' hle => absurd hle (hno O' hO')⟩
    rw [hc.divs i cc hcc] at h1
    obtain ⟨r, hr, e⟩ := mem_spanIn_singleton_iff.1 h1
    apply hfsnu
    refine ⟨hfsR, fun h0 => ?_, ?_⟩
    · rw [h0, mul_zero] at e
      exact one_ne_zero e
    · rw [← eq_inv_of_mul_eq_one_left e.symm]
      exact hr
  obtain ⟨hO'Di, hO'ne⟩ := hO'D
  have hO'O'' : O' ≠ O'' := fun e => Set.disjoint_left.1 (hdis i j (Ne.symm hji)) hO'Di (e ▸ hO''D)
  obtain ⟨⟨C, hS⟩, -⟩ := h.dd.2 cc hR'X h1R'
  have hπR : h.F.π cc ⊆ cc := by
    obtain ⟨A1, hA1, hRA1, hA1X⟩ := exists_isNormalAffineChart_of_mem h.F.var hR'X
    obtain ⟨S1, -, hS1A, -, hsp⟩ := h.F.idl A1 hA1 hA1X
    rw [hsp cc hRA1]
    exact spanIn_subset_of_subset (hS1A.trans (le_of_mem_spec hRA1))
  obtain ⟨hOW, hvalO, hnO⟩ := mem_modelSpace_of_mem_divisors h h.hO
  obtain ⟨hO'W, hvalO', hnO'⟩ := mem_modelSpace_of_mem_divisors h hO'Di
  obtain ⟨hO''W, hvalO'', hnO''⟩ := mem_modelSpace_of_mem_divisors h hO''D
  obtain ⟨l0, -, hiff0, hcen0⟩ := exists_boundaryEquation_center_of_le (isNormalVariety_modelSpace h) hR'W C hS hOW hvalO hR'O (spanIn_boundaryIdealWithDivisors_subset_nonUnitsIn hR'O hvalO h.hO hπR)
  obtain ⟨l1, -, hiff1, hcen1⟩ := exists_boundaryEquation_center_of_le (isNormalVariety_modelSpace h) hR'W C hS hO'W hvalO' hO'R (spanIn_boundaryIdealWithDivisors_subset_nonUnitsIn hO'R hvalO' hO'Di hπR)
  obtain ⟨l2, -, hiff2, hcen2⟩ := exists_boundaryEquation_center_of_le (isNormalVariety_modelSpace h) hR'W C hS hO''W hvalO'' hR'O'' (spanIn_boundaryIdealWithDivisors_subset_nonUnitsIn hR'O'' hvalO'' hO''D hπR)
  have hd01 : l0 ≠ l1 := by
    rintro rfl
    apply hO'ne
    exact Set.mem_singleton_iff.2 (le_antisymm
      (le_of_forall_mem_nonUnitsIn hR'O hcen1 (fun z hz hzO => (hiff1 z hz).2 ((hiff0 z hz).1 hzO)))
      (le_of_forall_mem_nonUnitsIn hO'R hcen0 (fun z hz hzO' => (hiff0 z hz).2 ((hiff1 z hz).1 hzO'))))
  have hd02 : l0 ≠ l2 := by
    rintro rfl
    apply hne''
    exact le_antisymm
      (le_of_forall_mem_nonUnitsIn hR'O hcen2 (fun z hz hzO => (hiff2 z hz).2 ((hiff0 z hz).1 hzO)))
      (le_of_forall_mem_nonUnitsIn hR'O'' hcen0 (fun z hz hzO' => (hiff0 z hz).2 ((hiff2 z hz).1 hzO')))
  have hd12 : l1 ≠ l2 := by
    rintro rfl
    apply hO'O''
    exact le_antisymm
      (le_of_forall_mem_nonUnitsIn hR'O'' hcen1 (fun z hz hzO => (hiff1 z hz).2 ((hiff2 z hz).1 hzO)))
      (le_of_forall_mem_nonUnitsIn hO'R hcen2 (fun z hz hzO' => (hiff2 z hz).2 ((hiff1 z hz).1 hzO')))
  obtain ⟨chart, hA0, hRA0, -⟩ := exists_isNormalAffineChart_of_mem (isNormalVariety_modelSpace h) hR'W
  have hpt : IsChartPoint cc := ⟨chart, hA0, hRA0⟩
  have := MonomialDegreeIdeal.isLocalRing_of_isChartPoint hpt
  have := MonomialDegreeIdeal.isNoetherianRing_of_isChartPoint hpt
  have hxm := MonomialDegreeIdeal.boundaryEquation_mem C hS
  have hf' := MonomialDegreeIdeal.maximalIdealGenerators_mem_maximalIdeal C hS
  have hspan := MonomialDegreeIdeal.span_maximalIdealGenerators C hS
  have hker := ker_restrictResidueMap_eq_span h hR'O C hS l0 hiff0
  have hsurj := restrictResidueMap_surjective h.ρ hR'O
  set f := MonomialDegreeIdeal.maximalIdealGenerators C hxm with hfdef
  set φ := restrictResidueMap h.ρ hR'O with hφdef
  have hnot : ∀ a b : Fin C.r, a ≠ l0 → b ≠ l0 → a ≠ b → ∀ s : cc,
      f (Sum.inl a) - s * f (Sum.inl b) ∉ RingHom.ker φ := by
    intro a b ha hb hab s hmem
    rw [hker] at hmem
    apply MonomialDegreeIdeal.notMem_span_image_comp_inl f hf' hspan C.dim (S := {l0, b}) (i := a) (by simp [ha, hab])
    have e : f (Sum.inl a) = (f (Sum.inl a) - s * f (Sum.inl b)) + s * f (Sum.inl b) := by ring
    rw [e]
    refine Ideal.add_mem _ (Ideal.span_mono (Set.singleton_subset_iff.2
      (Set.mem_image_of_mem (fun i => f (Sum.inl i)) (by simp : l0 ∈ ({l0, b} : Set (Fin C.r))))) hmem)
      (Ideal.mul_mem_left _ _ (Ideal.subset_span
        (Set.mem_image_of_mem (fun i => f (Sum.inl i)) (by simp : b ∈ ({l0, b} : Set (Fin C.r))))))
  have hy0 : ∀ a b : Fin C.r, a ≠ l0 → b ≠ l0 → a ≠ b → ((φ (f (Sum.inl a)) : residueSubalgebra h.O h.ρ cc) : h.KH) ≠ 0 := by
    intro a b ha hb hab h0
    apply hnot a b ha hb hab 0
    rw [RingHom.mem_ker, zero_mul, sub_zero]
    exact Subtype.ext h0
  have hdiv : ∀ a b : Fin C.r, a ≠ l0 → b ≠ l0 → a ≠ b →
      ((φ (f (Sum.inl a)) : residueSubalgebra h.O h.ρ cc) : h.KH) / ((φ (f (Sum.inl b)) : residueSubalgebra h.O h.ρ cc) : h.KH) ∉
        residueSubalgebra h.O h.ρ cc := by
    intro a b ha hb hab hq
    obtain ⟨s, hs⟩ := hsurj ⟨_, hq⟩
    apply hnot a b ha hb hab s
    rw [RingHom.mem_ker, map_sub, map_mul, hs]
    apply Subtype.ext
    have hb0 := hy0 b a hb ha (Ne.symm hab)
    change ((φ (f (Sum.inl a)) : residueSubalgebra h.O h.ρ cc) : h.KH) -
      ((φ (f (Sum.inl a)) : residueSubalgebra h.O h.ρ cc) : h.KH) / ((φ (f (Sum.inl b)) : residueSubalgebra h.O h.ρ cc) : h.KH) *
        ((φ (f (Sum.inl b)) : residueSubalgebra h.O h.ρ cc) : h.KH) = 0
    rw [div_mul_cancel₀ _ hb0, sub_self]
  rcases hdvr.1 (((φ (f (Sum.inl l1)) : residueSubalgebra h.O h.ρ cc) : h.KH) /
      ((φ (f (Sum.inl l2)) : residueSubalgebra h.O h.ρ cc) : h.KH)) with hq | hq
  · exact hdiv l1 l2 (Ne.symm hd01) (Ne.symm hd02) hd12 hq
  · rw [inv_div] at hq
    exact hdiv l2 l1 (Ne.symm hd02) (Ne.symm hd01) (Ne.symm hd12) hq

theorem existsLabelledSncCoordinates_of_zeroLocus_orderOne (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] (hV : ZeroLocusEquationSubsetBoundaryUnionTrace.{u} p) (hOrd : EquationOrderOneAlongOwnTrace.{u} p) : ExistsLabelledSncCoordinates.{u} p :=
  existsLabelledSncCoordinates_of_zeroLocus_notVanishing_orderOne p hV (equationNotVanishingAlongOtherTraces p) hOrd

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
