import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.DivisibilityBoundAt
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BoundaryDvrFiniteness
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.MonomialCoordinateDatum
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BoundaryCoordinateDatum
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BoundaryIdealPullback
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UnitMultipleCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DivisibilityBound IsLocalRing
open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing

set_option maxHeartbeats 1600000 in
theorem monomialExponentsBounded (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : MonomialExponentsBounded.{u} p := by
  intro K _ _ _ h _ j0 MM JJ hy _
  have hW' : IsNormalVariety (normalizedBlowup h.FH.X j0) := (isNormalVariety_and_isCoherentIdeal_pullback h.FH hy.q.1).1
  set Ξ : Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) :=
    {ξ | ξ ∈ normalizedBlowup h.FH.X j0 ∧ IsDiscreteValuationRing ξ ∧ (1 : h.KH) ∉ pullback h.FH.X h.FH.π ξ} with hΞdef
  have hΞ : Ξ.Finite := finite_discreteValuationRings_over_boundary h.FH hy.q.1
  have hper : ∀ ξ ∈ Ξ, ∃ n, ∃ e, e ∈ pullback h.FH.X h.FH.π ξ ∧ IsDivisibilityBoundAt h MM ξ e n := by
    rintro ξ ⟨hξW, hdvr, -⟩
    obtain ⟨e, heπ, heξ, he0⟩ := exists_ne_zero_mem_pullback h.FH hy.q.1 hξW
    obtain ⟨A, -, hξA, -⟩ := (NormalizedBlowupProperties.varietyProperties p).pt hW' hξW
    obtain ⟨n, hn⟩ := exists_isDivisibilityBoundAt h MM ξ hdvr ((NormalizedBlowupProperties.specAxioms p).spec_iff.1 hξA).1 heξ he0
    exact ⟨n, e, heπ, hn⟩
  choose! nf ef hef hnf using hper
  refine ⟨hΞ.toFinset.sup nf, ?_⟩
  intro c hc T hT _ _ hLoc _ gT πT fT _ hπ hf r s' x y σ γ α b hok
  obtain ⟨hy1, hα1, -, hreg, hrsp, -, hπsp, hfsp⟩ := hok
  have := hreg
  have hAT : ∀ a ∈ c.A, ∀ ha : a ∈ h.O, h.ρ ⟨a, ha⟩ ∈ T := fun a haA ha =>
    hLoc.1 (Subalgebra.mem_map.2 ⟨⟨a, ha⟩, c.chartRing_le_fractionChart haA, rfl⟩)
  have hπT : pullback h.FH.X h.FH.π T = spanIn T {(πT : h.KH)} := by
    rw [hπ]; exact pullback_boundaryIdeal_eq_spanIn_boundaryGenerator h hc T hT hAT
  have hxP : IsPartOfRegularSystemOfParameters T x := isPartOfRegularSystemOfParameters_of_append_left x _ hrsp
  have hx0 : ∀ l, x l ≠ 0 := fun l => ne_zero_of_isPartOfRegularSystemOfParameters x hxP l
  have hxm : ∀ l, x l ∈ maximalIdeal T := fun l => mem_maximalIdeal_of_isPartOfRegularSystemOfParameters x hxP l
  have hyne : ∀ i, y i ≠ 0 := by
    intro i
    by_cases hi : i ∈ Set.range σ
    · obtain ⟨j, rfl⟩ := hi
      have := ne_zero_of_isPartOfRegularSystemOfParameters _ hrsp (Fin.natAdd r j)
      simpa only [Fin.append_right] using this
    · rw [hy1 i hi]; exact one_ne_zero
  have hdivπ : ∀ l, x l ^ α l ∣ πT := by
    intro l
    have hm : πT ∈ Ideal.span {∏ l, x l ^ α l} := hπsp ▸ Ideal.mem_span_singleton_self _
    exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ l)).trans (Ideal.mem_span_singleton.1 hm)
  have hdivf : ∀ i l, x l ^ b i l ∣ fT i := by
    intro i l
    have hm : fT i ∈ Ideal.span {(∏ l, x l ^ b i l) * y i} := hfsp i ▸ Ideal.mem_span_singleton_self _
    exact ((Finset.dvd_prod_of_mem _ (Finset.mem_univ l)).trans (dvd_mul_right _ _)).trans
      (Ideal.mem_span_singleton.1 hm)
  have hfne : ∀ i, fT i ≠ 0 := by
    intro i h0
    have hm := Ideal.mem_span_singleton_self ((∏ l, x l ^ b i l) * y i)
    rw [← hfsp i, h0, Ideal.span_singleton_eq_bot.2 rfl, Ideal.mem_bot] at hm
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (hx0 l)) (hyne i) hm
  have hRel : ∀ ξ : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH, T ≤ ξ → IsAdmissibleChartAt h MM ξ c := fun ξ hTξ =>
    ⟨hc, fun a ha hO => hTξ (hAT a ha hO), fun i hi h0 => hfne i (Subtype.ext (by
      change (fT i : h.KH) = 0
      rw [hf i]; exact h0))⟩
  have hIsPt : IsChartPoint T := by
    obtain ⟨A, hA, hTA, -⟩ := (NormalizedBlowupProperties.varietyProperties p).pt hW' hT
    exact ⟨A, hA, hTA⟩
  have key : ∀ l, α l ≤ hΞ.toFinset.sup nf ∧ ∀ i, b i l ≤ hΞ.toFinset.sup nf := by
    intro l
    have hxnu : (x l : h.KH) ∈ nonUnitsIn T := ⟨(x l).2, fun hu =>
      (mem_maximalIdeal _).1 (hxm l) (((NormalizedBlowupProperties.specAxioms p).isU_iff (x l)).1 hu)⟩
    have hxne : (x l : h.KH) ≠ 0 := fun h0 => hx0 l (Subtype.ext h0)
    obtain ⟨ξ, hξT, hdvr, hξx⟩ := (NormalizedBlowupProperties.krullDomainProperties p).ex hIsPt hxnu hxne
    have hTξ : T ≤ ξ := ((NormalizedBlowupProperties.specAxioms p).spec_iff.1 hξT).2.1
    have hξW : ξ ∈ normalizedBlowup h.FH.X j0 := (((NormalizedBlowupProperties.varietyProperties p).gen hW' hT).1 hξT).1
    let ι := Subalgebra.inclusion hTξ
    have hxξ : ¬ IsUnit (ι (x l)) := fun hu => hξx (((NormalizedBlowupProperties.specAxioms p).isU_iff (ι (x l))).2 hu)
    have hmul : ∀ e ∈ pullback h.FH.X h.FH.π ξ, ∃ z : ξ, (z : h.KH) = e ∧ ι πT ∣ z := by
      intro e he
      rw [pullback_eq_spanIn_pullback_of_le h.FH hy.q.1 hT hξW hTξ, hπT] at he
      obtain ⟨t, ht⟩ := exists_eq_mul_of_mem_spanIn_spanIn_singleton hTξ he
      exact ⟨t * ι πT, ht.symm, dvd_mul_left _ _⟩
    have hdπ : ι (x l) ^ α l ∣ ι πT := by rw [← map_pow]; exact map_dvd ι (hdivπ l)
    have h1 : (1 : h.KH) ∉ pullback h.FH.X h.FH.π ξ := by
      intro h1
      obtain ⟨z, hz, hdz⟩ := hmul 1 h1
      have hz1 : z = 1 := Subtype.ext hz
      have hd1 : ι (x l) ∣ (1 : ξ) :=
        hz1 ▸ ((dvd_pow_self _ (by have := hα1 l; omega)).trans hdπ).trans hdz
      exact hxξ (isUnit_of_dvd_one hd1)
    have hξΞ : ξ ∈ Ξ := ⟨hξW, hdvr, h1⟩
    have hle : nf ξ ≤ hΞ.toFinset.sup nf := Finset.le_sup (hΞ.mem_toFinset.2 hξΞ)
    obtain ⟨hb1, hb2⟩ := hnf ξ hξΞ
    obtain ⟨z, hz, hdz⟩ := hmul (ef ξ) (hef ξ hξΞ)
    refine ⟨(hb1 (ι (x l)) hxξ (α l) z hz (hdπ.trans hdz)).le.trans hle, fun i => ?_⟩
    have hdf : ι (x l) ^ b i l ∣ ι (fT i) := by rw [← map_pow]; exact map_dvd ι (hdivf i l)
    exact (hb2 c (hRel ξ hTξ) (ι (x l)) hxξ (b i l) i (ι (fT i)) _ (hf i) hdf).le.trans hle
  exact ⟨fun l => (key l).1, fun i l => (key l).2 i⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
