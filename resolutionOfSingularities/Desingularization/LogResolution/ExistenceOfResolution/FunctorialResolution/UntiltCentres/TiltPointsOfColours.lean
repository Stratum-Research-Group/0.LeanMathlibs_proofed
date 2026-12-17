import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.ClosedPointValuation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.ColourSupports
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.GenericTiltPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.TiltPointCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.TiltPointsOfColours
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.mem_iUnion_col_iff {s : ℕ} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p} (L : Fin s → Finset (Fin χ.n)) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S)
    (τb : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* O) (y : Spec (CommRingCat.of O)) :
    (tb.point τb).base y ∈ ⋃ n, tb.colour χ.C L n ↔
      ∃ n, ∃ l ∈ L n, τb (Ideal.Quotient.mk _ (χ.C.coord l)) ∈ (show PrimeSpectrum O from y).asIdeal := by
  rw [Set.mem_iUnion]
  refine exists_congr fun n => ?_
  show tb.e.hom.base ((tb.point τb).base y) ∈ ⋃ l ∈ L n, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltCoordZeroLocus p χ.C l ↔ _
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.tilt_point_base_apply]
  simp only [Set.mem_iUnion, exists_prop]
  refine exists_congr fun l => and_congr_right fun _ => ?_
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.mem_zeroLocus_spec_iff _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.isTiltPt_of_colour [IsDomain O] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {s : ℕ} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p}
    {L : Fin s → Finset (Fin χ.n)} {γ : Fin χ.n → ℕ} (hL : χ.IsStrictWithColours X L γ) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S)
    (τb : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* O) (x : Spec (CommRingCat.of O))
    (hx : IsClosed ({x} : Set (Spec (CommRingCat.of O)))) (hcl : (tb.point τb).base x ∈ ⋃ n, tb.colour χ.C L n)
    (hgen : (tb.point τb).base (genericPoint (Spec (CommRingCat.of O))) ∉ ⋃ n, tb.colour χ.C L n) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp χ.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) := by
  refine ⟨?_, ?_⟩
  · intro h0
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer at h0
    rw [Finset.prod_eq_zero_iff] at h0
    obtain ⟨i, -, hi⟩ := h0
    have hα : χ.C.α i ≠ 0 := by
      intro h
      rw [h, pow_zero] at hi
      exact one_ne_zero hi
    have hxs : i ∈ χ.C.xs := by
      by_contra hn
      exact hα (χ.C.α_zero i hn)
    have hti : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb (χ.C.coord i) = 0 := (pow_eq_zero_iff hα).1 hi
    apply hgen
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.mem_iUnion_col_iff]
    have hg : (show PrimeSpectrum O from genericPoint (Spec (CommRingCat.of O))).asIdeal = ⊥ := by
      rw [genericPoint_eq_bot_of_affine]; rfl
    obtain ⟨n, l, hl, hmem⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.exists_colour_of_mem hL (PrimeSpectrum.comap τb (genericPoint (Spec (CommRingCat.of O)))) i hxs
      (by
        show τb _ ∈ (show PrimeSpectrum O from genericPoint (Spec (CommRingCat.of O))).asIdeal
        rw [hg]; exact hti)
    exact ⟨n, l, hl, hmem⟩
  · obtain ⟨n, l, hl, hmem⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.mem_iUnion_col_iff L tb τb x).1 hcl
    have hv : Vp.v (τb (Ideal.Quotient.mk _ (χ.C.coord l))) < 1 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.mem_closedPoint_iff_valuation_lt_one Vp x hx _).1 hmem
    have hlx : l ∈ χ.C.xs := (hL.2.2.2.2.2.2.2 n).1 hl
    have hαl : χ.C.α l ≠ 0 := by
      have := χ.C.α_pos l hlx
      omega
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer
    rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
    have hrest : ∏ i ∈ Finset.univ.erase l, Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb (χ.C.coord i) ^ χ.C.α i) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => (zero_le ..)) (fun _ _ => Vp.le_one _)
    calc Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb (χ.C.coord l) ^ χ.C.α l) * ∏ i ∈ Finset.univ.erase l, Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb (χ.C.coord i) ^ χ.C.α i)
        ≤ Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb (χ.C.coord l) ^ χ.C.α l) := mul_le_of_le_one_right ((zero_le ..)) hrest
      _ ≤ Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb (χ.C.coord l)) := by
          rw [map_pow]
          exact pow_le_of_le_one ((zero_le ..)) (Vp.le_one _) hαl
      _ < 1 := hv

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.TiltPointsOfColours
