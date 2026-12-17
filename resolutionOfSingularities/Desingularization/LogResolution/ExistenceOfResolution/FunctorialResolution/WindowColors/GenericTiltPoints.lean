import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.ColorsOfPrimes
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.TiltPointCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.GenericTiltPoints
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.tilt_point_base_apply {S : Type u} [CommRing S] (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) (τb : (S ⧸ Ideal.span {((p : ℕ) : S)}) →+* O)
    (x : Spec (CommRingCat.of O)) :
    tb.e.hom.base ((tb.point τb).base x) = (Spec.map (CommRingCat.ofHom τb)).base x := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt.point, Scheme.Hom.comp_apply, Scheme.inv_hom_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.closed_point_mem_color {s : ℕ} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p} {L : Fin s → Finset (Fin χ.n)}
    {γ : Fin χ.n → ℕ} (hL : χ.IsStrictWithColours X L γ) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S) (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    (τb : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* O) (hτ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp χ.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb))
    (x : Spec (CommRingCat.of O)) (hx : IsClosed ({x} : Set (Spec (CommRingCat.of O)))) :
    (tb.point τb).base x ∈ ⋃ n, tb.colour χ.C L n := by
  have hM : (show PrimeSpectrum O from x).asIdeal.IsMaximal :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).1 hx
  obtain ⟨l, hl, hsm⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.exists_coord_valuation_lt_one Vp χ.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) hτ
  have hlM := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.mem_maximal_of_valuation_lt_one Vp _ hM _ hsm
  have hp : ((p : ℕ) : χ.S) ∈ Ideal.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) (show PrimeSpectrum O from x).asIdeal := by
    rw [Ideal.mem_comap, map_natCast, CharP.cast_eq_zero]
    exact Ideal.zero_mem _
  obtain ⟨n, l', hl', ht⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.exists_color_of_mem_prime hL _ hp hl (Ideal.mem_comap.2 hlM)
  refine Set.mem_iUnion.2 ⟨n, ?_⟩
  show tb.e.hom.base ((tb.point τb).base x) ∈ ⋃ l ∈ L n, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltCoordZeroLocus p χ.C l
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.tilt_point_base_apply]
  exact Set.mem_iUnion₂.2 ⟨l', hl', (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.mem_zeroLocus_spec_iff _ _).2 ht⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.tilt_point_generic_off_color [IsDomain O] {s : ℕ} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p} {L : Fin s → Finset (Fin χ.n)}
    {γ : Fin χ.n → ℕ} (hL : χ.IsStrictWithColours X L γ) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S) (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    (τb : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* O) (hτ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp χ.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.GenericPointMapsInto (tb.point τb) (⋃ n, tb.colour χ.C L n)ᶜ := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.GenericPointMapsInto
  intro h
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h
  change tb.e.hom.base ((tb.point τb).base _) ∈ ⋃ l ∈ L n, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltCoordZeroLocus p χ.C l at hn
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.tilt_point_base_apply, genericPoint_eq_bot_of_affine] at hn
  obtain ⟨l', hl', hz⟩ := Set.mem_iUnion₂.1 hn
  have h0 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.mem_zeroLocus_spec_iff _ _).1 hz
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.tiltPoint_coord_ne_zero Vp χ.C _ hτ ((hL.2.2.2.2.2.2.2 n).1 hl') (Ideal.mem_bot.1 h0)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.GenericTiltPoints
