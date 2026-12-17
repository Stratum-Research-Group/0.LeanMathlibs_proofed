import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.RadiusPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.MovesThroughChartPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.ReductionToImagePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.UntiltPointsOfChartMaps
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MaxNormMonomialTiltOfUntilt.UntiltNormMatchingUpward
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.SameCenterComposition
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.isChartUntiltPoint_comp (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V V' : Scheme.{u}} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p} {χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V' p} (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p χ.C χ'.C)
    {j : χ'.S →+* WittVector p O} (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ' j) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ (j.comp Φ.Φ) := by
  obtain ⟨⟨τ₀, hL⟩, hd⟩ := hj
  refine ⟨⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.isLift_comp_logLift Vp Φ hL hd⟩, ?_⟩
  have hFFe : (j.comp Φ.Φ) (χ.C.equation p) = j Φ.v * j (χ'.C.equation p) := by
    rw [RingHom.comp_apply, Φ.map_relation, map_mul]
  rw [hFFe]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MaxNormMonomialTiltOfUntilt.isDistinguished_isUnit_mul Vp ((Φ.v_unit).map j) hd

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.span_chart_equation_comp {n n' : ℕ} {S S' : Type u} [CommRing S] [CommRing S'] {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S'}
    (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C') (j : S' →+* WittVector p O) :
    Ideal.span {j (Φ.Φ (C.equation p))} = Ideal.span {j (C'.equation p)} := by
  rw [Φ.map_relation, map_mul]
  exact Ideal.span_singleton_mul_left_unit ((Φ.v_unit).map j) _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.hasSameCenter_of_sub_mem (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {S : Type u} [CommRing S] {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ)
    {j j₂ : S →+* WittVector p O} (h : ∀ s, j₂ s - j s ∈ Ideal.span {ξ}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j j₂ := by
  intro s
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (h s)
  obtain ⟨a, w, ha, -, rfl⟩ := hξ
  rw [← hr, map_mul, map_add, map_mul]
  have h0 : WittVector.constantCoeff ((p : ℕ) : WittVector p O) = 0 := by
    rw [map_natCast]; exact CharP.cast_eq_zero O p
  have h1 : WittVector.constantCoeff (WittVector.teichmuller p a) = a := by
    simp [WittVector.constantCoeff, WittVector.teichmuller_coeff_zero]
  rw [map_mul (WittVector.constantCoeff) ((p : ℕ) : WittVector p O) w, h0, h1, zero_mul, add_zero]
  calc Vp.v (WittVector.constantCoeff r) * Vp.v a ≤ 1 * Vp.v a :=
        mul_le_mul_of_nonneg_right (Vp.le_one _) zero_le'
    _ = Vp.v a := one_mul _
    _ < 1 := ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.hasSameCenter_trans (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {S : Type u} [CommRing S] {j₁ j₂ j₃ : S →+* WittVector p O}
    (h₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j₁ j₂) (h₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j₂ j₃) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j₁ j₃ := by
  intro s
  have e : j₃ s - j₁ s = (j₃ s - j₂ s) + (j₂ s - j₁ s) := by ring
  rw [e, map_add]
  exact lt_of_le_of_lt (Vp.v.map_add _ _) (max_lt (h₂ s) (h₁ s))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.hasSameCenter_comp (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {S S' : Type u} [CommRing S] [CommRing S'] (Φ : S →+* S')
    {j j' : S' →+* WittVector p O} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j j') : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp (j.comp Φ) (j'.comp Φ) :=
  fun s => h (Φ s)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.SameCenterComposition
