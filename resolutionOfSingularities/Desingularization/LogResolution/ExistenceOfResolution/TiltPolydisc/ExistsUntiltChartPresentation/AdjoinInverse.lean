import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.PrimeOfCoordinateSpan
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.QuotientFiniteType
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverse
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.AdjoinInverse
section
section
open IsLocalRing
universe u

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.logChartHomTilt {p n₀ n : ℕ} {S S' : Type u} [CommRing S] [CommRing S'] {C₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n₀ S} {C₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S'}
    (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C₀ C₁) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C₀) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C₁) where
  Φ := L.Φ
  a := L.a
  a_zero := L.a_zero
  u := L.u
  u_unit := L.u_unit
  hx := L.hx
  v := 1
  v_unit := isUnit_one
  map_relation := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart]
  wπ := L.wπ
  wπ_unit := L.wπ_unit
  hπ := L.hπ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.logChartHomTilt_map {p n₀ n : ℕ} {S S' : Type u} [CommRing S] [CommRing S'] {C₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n₀ S} {C₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S'}
    (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C₀ C₁) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.logChartHomTilt L).Φ = L.Φ := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.exists_localizationAway_span_p_coord_isPrime_forall {n : ℕ} {S : Type u} [CommRing S] [IsNoetherianRing S] (p : ℕ) [hp : Fact p.Prime] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)
    (hft : (Int.castRingHom (S ⧸ Ideal.span {(p : S)})).FiniteType) (z : Ideal S) [z.IsPrime]
    (hpz : (p : S) ∈ z) (hxz : ∀ i ∈ C.xs, C.coord i ∈ z) :
    ∃ h ∉ z, ∀ g ∉ z, ∀ l ∈ C.xs,
      ((Ideal.span {(p : S), C.coord l}).map (algebraMap S (Localization.Away (h * g)))).IsPrime := by
  classical
  choose! hh hhz hhp using fun l (hl : l ∈ C.xs) => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.exists_localizationAway_span_p_coord_isPrime p C hft z hpz hxz l hl
  refine ⟨∏ l ∈ C.xs, hh l, ?_, ?_⟩
  · intro hmem
    obtain ⟨l, hl, hlz⟩ := Ideal.IsPrime.prod_mem_iff.1 hmem
    exact hhz l hl hlz
  · intro g hg l hl
    have e : (∏ l ∈ C.xs, hh l) * g = hh l * ((∏ l' ∈ C.xs.erase l, hh l') * g) := by
      rw [← Finset.mul_prod_erase _ _ hl, mul_assoc]
    rw [e]
    refine hhp l hl _ ?_
    intro hmem
    rcases (‹z.IsPrime›).mem_or_mem hmem with h1 | h1
    · obtain ⟨l', hl', hlz⟩ := Ideal.IsPrime.prod_mem_iff.1 h1
      exact hhz l' (Finset.mem_of_mem_erase hl') hlz
    · exact hg h1

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.adjoinInv_mono_of_dvd {A : Subalgebra Λ K} {f g r : K} (hr : r ∈ A) (hfg : g = f * r) (hg0 : g ≠ 0) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv A f ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv A g := by
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.le_adjoinInv A g) ?_
  have hf0 : f ≠ 0 := fun h => hg0 (by rw [hfg, h, zero_mul])
  have hr0 : r ≠ 0 := fun h => hg0 (by rw [hfg, h, mul_zero])
  have : f⁻¹ = r * g⁻¹ := by rw [hfg]; field_simp
  rw [this]
  exact mul_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.le_adjoinInv A g hr) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.inv_mem_adjoinInv A g)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.adjoinInv_eq_self {A : Subalgebra Λ K} {F : K} (hF : F⁻¹ ∈ A) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv A F = A :=
  le_antisymm (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv_le le_rfl hF) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.le_adjoinInv A F)

end

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.AdjoinInverse
