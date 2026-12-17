import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.LiftSituation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.NormSets
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.LocalFactorization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.QuotientEvaluation
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TwistedMoveLift.MonomialNorm
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.PointLift
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.lift_point (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) (hSF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp) {Y : Scheme.{u}} (χz : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Y p)
    {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (Jg : S →+* MvPowerSeries (Fin n) (WittVector p O))
    (ρ : WittVector p O)
    (φ : (χz.S ⧸ Ideal.span {χz.C.equation p}) →+* (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ (C.equation p)}))
    (hspan : Ideal.span {φ (Ideal.Quotient.mk _ (∏ i, χz.C.coord i ^ χz.C.α i))} =
      Ideal.span {Ideal.Quotient.mk _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ (∏ i, C.coord i ^ C.α i))})
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →+* WittVector p O) (τ₀ : Fin n → O)
    (hLψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp C (ψ.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ)) τ₀) :
    ∃ jz : χz.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χz jz ∧
      Ideal.span {jz (χz.C.equation p)} = Ideal.span {ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ (C.equation p))} ∧
      ∀ s, Ideal.Quotient.mk _ (jz s) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.quotientEval ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ (C.equation p)) (φ (Ideal.Quotient.mk _ s)) := by
  have hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ (C.equation p))) := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished Vp _ _ C _ τ₀ hLψ
  set w := ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ (∏ i, C.coord i ^ C.α i)) with hw
  set u := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.quotientEval ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ (C.equation p)) (φ (Ideal.Quotient.mk _ (∏ i, χz.C.coord i ^ χz.C.α i))) with hu
  have hs2 : Ideal.span {u} = Ideal.span {Ideal.Quotient.mk (Ideal.span {ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ (C.equation p))}) w} := by
    have := congrArg (Ideal.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.quotientEval ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ (C.equation p)))) hspan
    simp only [Ideal.map_span, Set.image_singleton] at this
    rw [hu, this, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.quotientEval_mk]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hs2 ▸ Ideal.subset_span rfl : u ∈ Ideal.span {(Ideal.Quotient.mk
    (Ideal.span {ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ (C.equation p))}) w)})
  obtain ⟨d, hd'⟩ := Ideal.mem_span_singleton'.1 (hs2.symm ▸ Ideal.subset_span rfl : Ideal.Quotient.mk
    (Ideal.span {ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ (C.equation p))}) w ∈ Ideal.span {u})
  obtain ⟨c', rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨d', rfl⟩ := Ideal.Quotient.mk_surjective d
  have hval : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ (C.equation p))) w = Vp.v (∏ i, τ₀ i ^ C.α i) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TwistedMoveLift.untiltNorm_monomial (Vp := Vp) hd C hLψ
  have ha1 : Ideal.Quotient.mk (Ideal.span {ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ (C.equation p))}) (c' * w) = u := by rw [map_mul, hc]
  have hle1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ (C.equation p))) (c' * w) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ (C.equation p))) w :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_mul_le Vp _ c' w
  have hle2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ (C.equation p))) w ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ (C.equation p))) (c' * w) := by
    have hm : w - d' * (c' * w) ∈ Ideal.span {ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ (C.equation p))} := by
      rw [← Ideal.Quotient.eq, map_mul, ha1, hd']
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_congr_mod Vp _ hm]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_mul_le Vp _ d' _
  have heq := le_antisymm hle1 hle2
  have hpos : 0 < Vp.v (∏ i, τ₀ i ^ C.α i) :=
    pos_iff_ne_zero.2 (fun h0 => hLψ.2.1 (Vp.eq_zero _ h0))
  obtain ⟨jz, hjz, h1, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_chart_point_lift p Y χz O Vp hAC hSF _ hd ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.quotientEval ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ (C.equation p))).comp φ)
    ⟨c' * w, by rw [ha1, hu]; rfl, by rw [heq, hval]; exact hpos, by rw [heq, hval]; exact hLψ.2.2⟩
  exact ⟨jz, hjz, h1, h2⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.PointLift
