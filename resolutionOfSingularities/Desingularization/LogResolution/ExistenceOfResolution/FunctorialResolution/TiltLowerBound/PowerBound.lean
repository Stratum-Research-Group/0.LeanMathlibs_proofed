import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExistenceOfTiltIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.BoundednessConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.GlobalIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.LargeRootExponent
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.SmallRootExponent
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.TiltGenerators
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceInBall
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.TeichmullerLift
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.PowerBound
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [hp : Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.exists_tilt_power_bound {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (J : X.V.IdealSheafData) (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBallStable X J) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p)
    (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (hχ : χ.IsStrictWithColours X L γ) :
    ∃ q : ℕ, 0 < q ∧ ∃ T' : Finset χ.S, T'.Nonempty ∧ ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
      (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
      ∀ (j : χ.S →+* WittVector p O) (τb : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* O),
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ.C j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb) →
        ((T'.sup fun t => Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb t) : ℝ≥0) : ℝ) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J ^ q := by
  obtain ⟨-, hsupp, hball⟩ := hJ
  set xa : χ.S := ∏ i, χ.C.coord i ^ χ.C.α i with hxa
  set K := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal (J.comap χ.c)).comap (Ideal.Quotient.mk (Ideal.span {χ.C.equation p})) with hK
  obtain ⟨H, hH⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.exists_finset_span_eq (p := p) χ.S hχ.2.2.1 K
  have hπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdeal (X.π.comap χ.c) = Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) xa} := by
    apply SetLike.coe_injective
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.globalIdealOfSpec_eq]
    exact hχ.2.2.2.2.1
  have hsupp' : ((J.comap χ.c).support : Set (Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})))) ⊆
      ((X.π.comap χ.c).support : Set (Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})))) := by
    rw [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap]
    exact fun y hy => hsupp hy
  obtain ⟨M, hM⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.exists_pow_mem_globalIdeal (J.comap χ.c) (X.π.comap χ.c) _ hsupp' hπ
  have hxaM : xa ^ M ∈ Ideal.span (H : Set χ.S) := by
    rw [hH, hK, Ideal.mem_comap, map_pow]; exact hM
  obtain ⟨q, T', hq, hmem, hkey⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.exists_tilt_generators_bounding_untilt_norm (p := p) χ.n χ.S χ.C H M
  refine ⟨q, hq, T', ⟨_, hmem⟩, ?_⟩
  intro O _ _ _ Vp hAC hF1 j τb hj hcorr
  set τ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb with hτdef
  obtain ⟨jτ, hjT, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_unique_teichmuller_lift (p := p) (O := O) χ.n χ.S χ.C τ
  have htp : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp χ.C τ := hcorr.1
  obtain ⟨hL, hD⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.teichmuller_lift_isPointLift Vp χ.n χ.S χ.C τ jτ htp hjT
  have hchτ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ jτ := ⟨⟨_, hL⟩, hD⟩
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp
  obtain ⟨⟨τ₀, hLj⟩, hDj⟩ := hj
  have hcb := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.correspondsIffInBall_of_untiltNormIsValuation Vp χ.n χ.S hN hAC χ.C j jτ τ₀ τ hLj hDj htp hjT).1 hcorr
  have hr0 : 2 ≤ X.r0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.two_le_rootExponent s X χ L γ hχ O Vp j ⟨⟨τ₀, hLj⟩, hDj⟩
  set wγ := Vp.v (∏ i, τ (χ.C.coord i) ^ γ i) with hwγ
  have hxal : Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer χ.C τ) = wγ ^ X.r0 := by
    rw [hwγ, ← map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer, ← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hχ.2.2.2.1 i, ← pow_mul, mul_comm]
  have hpos : 0 < Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer χ.C τ) := pos_iff_ne_zero.2 fun h => htp.1 (Vp.eq_zero _ h)
  have hw1 : wγ < 1 := by
    by_contra hc
    push Not at hc
    have : wγ = 1 := le_antisymm (Vp.le_one _) hc
    have h2 := htp.2
    rw [hxal, this, one_pow] at h2
    exact lt_irrefl _ h2
  have hw0 : 0 < wγ := pos_iff_ne_zero.2 fun h => by
    rw [hxal, h, zero_pow (by omega)] at hpos; exact lt_irrefl _ hpos
  have hlt : Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer χ.C τ) < wγ := by
    rw [hxal]; exact pow_lt_self_of_lt_one₀ hw0 hw1 (by omega)
  have hTγ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (jτ (χ.C.equation p)) (jτ (∏ l, χ.C.coord l ^ γ l)) = wγ := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.teichmuller_prod_pow χ.C τ jτ hjT γ]; exact (hN _ hD).1 _
  have hballeq := hball O Vp hAC hF1 χ L γ hχ jτ j hchτ ⟨⟨τ₀, hLj⟩, hDj⟩ hcb.1
    (by rw [hTγ]; exact_mod_cast lt_of_le_of_lt hcb.2 hlt)
  rw [← hballeq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.chartIdealUntiltNorm_eq_sup Vp χ jτ hD J H (by rw [hH])]
  have hxaMv : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (jτ (χ.C.equation p)) (jτ (xa ^ M)) = Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer χ.C τ) ^ M := by
    rw [map_pow, hxa, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.teichmuller_prod_pow χ.C τ jτ hjT χ.C.α, ← map_pow, (hN _ hD).1, map_pow]
    rfl
  have hge : Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer χ.C τ) ^ M ≤ H.sup fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (jτ (χ.C.equation p)) (jτ h) := by
    rw [← hxaMv]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.untiltNorm_le_sup_of_mem_span Vp jτ _ hD H _ hxaM
  have hk := hkey O Vp τ jτ htp hjT
  rw [max_eq_left hge] at hk
  rw [← hk, NNReal.coe_pow]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.PowerBound
