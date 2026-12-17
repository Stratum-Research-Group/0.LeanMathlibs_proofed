import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.ResidueMaps
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.SpanOfCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.SameCentreCongruence

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.sub_mem_span_of_same_center (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j j' : S →+* WittVector p O)
    {τ₀' : Fin n → O} (hL' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp C j' τ₀') (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j j')
    (ht : ∀ i, j' (C.coord i) - j (C.coord i) ∈ Ideal.span {j' (C.equation p)}) (s : S) :
    j' s - j s ∈ Ideal.span {j' (C.equation p)} := by
  have hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j' (C.equation p)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished Vp n S C j' τ₀' hL'
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hξ
  have hsub : ∀ (c : O), ∀ i, j' (C.coord i) - j (C.coord i) ∈
      Ideal.span ({WittVector.teichmuller p c, j' (C.equation p)} : Set (WittVector p O)) := fun c i =>
    Ideal.span_mono (Set.subset_insert _ _) (ht i)
  have hsmall : ∀ c : O, c ≠ 0 → Vp.v c < 1 → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (C.equation p)) (j' s - j s) ≤ Vp.v c :=
    fun c hc0 hc1 =>
      (hN.2.2.2.1 _ c).2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.sub_mem_span_of_coords Vp C j j' hL' hc0 hc1 hS (hsub c) s)
  refine (hN.2.2.2.2.1 _).1 ?_
  set x : NNReal := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (C.equation p)) (j' s - j s) with hx
  have hx1 : x ≤ 1 := hN.2.2.2.2.2.1 _
  by_contra hne
  have hpos : 0 < x := pos_iff_ne_zero.2 hne
  have hr0 : 0 < x / 2 := half_pos hpos
  have hlt : x / 2 < x := half_lt_self hpos
  obtain ⟨c, hc⟩ := Vp.exists_val (x / 2) hr0 (le_trans hlt.le hx1)
  have hc0 : c ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hc
    exact (ne_of_gt hr0) hc.symm
  have hle := hsmall c hc0 (by rw [hc]; exact lt_of_lt_of_le hlt hx1)
  rw [hc] at hle
  exact (not_le.2 hlt) hle

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittResidueCentres.SameCentreCongruence
