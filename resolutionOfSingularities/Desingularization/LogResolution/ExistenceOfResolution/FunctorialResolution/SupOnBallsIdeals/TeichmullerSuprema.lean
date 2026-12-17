import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.RadiusOfCloseBalls
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.FinsetSuprema
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.SupremaOnBalls
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.BallNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.GlobalIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.LargeRootExponent
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.SmallRootExponent
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceInBall
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.TeichmullerLift
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltNormApproximationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.TeichmullerSuprema
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.supOnBall_eq_teichmuller (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (I : X.V.IdealSheafData)
    {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p} {L : Fin s → Finset (Fin χ.n)} {γ : Fin χ.n → ℕ} (hχ : χ.IsStrictWithColours X L γ)
    (H : Finset χ.S)
    (hH : Ideal.span (H : Set χ.S) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal (I.comap χ.c)).comap (Ideal.Quotient.mk _)) (M : ℕ)
    (hxaM : (∏ i, χ.C.coord i ^ χ.C.α i) ^ M ∈ Ideal.span (H : Set χ.S))
    {j : χ.S →+* WittVector p O} (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) {τ : χ.S →+* O} (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ.C j τ)
    {jτ : χ.S →+* WittVector p O} (hjT : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift χ.C τ jτ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.supOnBall Vp χ γ j I = ((max (H.sup fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.supNormOnBall Vp χ.C jτ (Vp.v (∏ i, τ (χ.C.coord i) ^ γ i)) h)
      (Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer χ.C τ) ^ M) : ℝ≥0) : ℝ) := by
  have htp : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp χ.C τ := hc.1
  obtain ⟨hL, hD⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.teichmuller_lift_isPointLift Vp χ.n χ.S χ.C τ jτ htp hjT
  have hchτ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ jτ := ⟨⟨_, hL⟩, hD⟩
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp
  have hj' := hj
  obtain ⟨⟨τ₀, hLj⟩, hDj⟩ := hj'
  have hcb := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.correspondsIffInBall_of_untiltNormIsValuation Vp χ.n χ.S hN hAC χ.C j jτ τ₀ τ hLj hDj htp hjT).1 hc
  have hr0 : 2 ≤ X.r0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.two_le_rootExponent s X χ L γ hχ O Vp j hj
  set wγ := Vp.v (∏ i, τ (χ.C.coord i) ^ γ i) with hwγ
  have hxal : Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer χ.C τ) = wγ ^ X.r0 := by
    rw [hwγ, ← map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer, ← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hχ.2.2.2.1 i, ← pow_mul, mul_comm]
  have hpos : 0 < Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer χ.C τ) := pos_iff_ne_zero.2 fun h => htp.1 (Vp.eq_zero _ h)
  have hw1 : wγ < 1 := by
    by_contra hc'
    push Not at hc'
    have : wγ = 1 := le_antisymm (Vp.le_one _) hc'
    have h2 := htp.2
    rw [hxal, this, one_pow] at h2
    exact lt_irrefl _ h2
  have hw0 : 0 < wγ := pos_iff_ne_zero.2 fun h => by
    rw [hxal, h, zero_pow (by omega)] at hpos; exact lt_irrefl _ hpos
  have hlt : Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer χ.C τ) < wγ := by
    rw [hxal]; exact pow_lt_self_of_lt_one₀ hw0 hw1 (by omega)
  have hTγ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (jτ (χ.C.equation p)) (jτ (∏ l, χ.C.coord l ^ γ l)) = wγ := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.teichmuller_prod_pow χ.C τ jτ hjT γ]; exact (hN _ hD).1 _
  obtain ⟨hR, hball⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.radius_eq_of_close Vp hAC hχ hchτ hj hcb.1 (by rw [hTγ]; exact lt_of_le_of_lt hcb.2 hlt)
  have e1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.supOnBall Vp χ γ j I = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.supOnBall Vp χ γ jτ I := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.supOnBall
    rw [hR]
    congr 1
    ext r
    constructor
    · rintro ⟨j₁, h1, h2, h3, rfl⟩
      obtain ⟨h4, h5⟩ := (hball j₁ h1).1 ⟨h2, by exact_mod_cast h3⟩
      exact ⟨j₁, h1, h4, by exact_mod_cast h5, rfl⟩
    · rintro ⟨j₁, h1, h2, h3, rfl⟩
      obtain ⟨h4, h5⟩ := (hball j₁ h1).2 ⟨h2, by exact_mod_cast h3⟩
      exact ⟨j₁, h1, h4, by exact_mod_cast h5, rfl⟩
  rw [e1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.supOnBall_eq_finset_sup Vp χ γ jτ hchτ I H hH, hTγ]
  have hxaMv : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (jτ (χ.C.equation p)) (jτ ((∏ i, χ.C.coord i ^ χ.C.α i) ^ M)) = Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer χ.C τ) ^ M := by
    rw [map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.teichmuller_prod_pow χ.C τ jτ hjT χ.C.α, ← map_pow, (hN _ hD).1, map_pow]
    rfl
  have hge : Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer χ.C τ) ^ M ≤ H.sup fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.supNormOnBall Vp χ.C jτ wγ h := by
    rw [← hxaMv]
    refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.untiltNorm_le_sup_of_mem_span Vp jτ _ hD H _ hxaM).trans (Finset.sup_mono_fun fun h _ => ?_)
    refine le_csSup ⟨1, by rintro _ ⟨_, _, -, -, -, -, rfl⟩; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.untiltNorm_le_one Vp _ _⟩
      ⟨jτ, _, hL, hD, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.sameCentre_refl Vp jτ, by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.untiltDistance_self]; exact zero_le, rfl⟩
  rw [max_eq_left hge]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.TeichmullerSuprema
