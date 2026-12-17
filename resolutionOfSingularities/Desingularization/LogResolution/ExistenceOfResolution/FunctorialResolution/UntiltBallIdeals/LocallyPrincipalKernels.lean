import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.ExtendedCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.LiftSituation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.AffineWholeSpace
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.EffectiveCartierComap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.RescaledConstants
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltQuotientNormality.PowerSeriesQuotients
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallIdeals.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallIdeals.TeichmullerFactor
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartBasicSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallIdeals.LocallyPrincipalKernels
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallIdeals.ideal_eq_span_teichmuller_of_ball_conditions (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O))
    (hv : Vp.v π₀ < 1) (Φ : MvPowerSeries (Fin n) (WittVector p O)) (hΦ : Φ = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h) (ξ : WittVector p O)
    (hξ : MvPowerSeries.constantCoeff Φ = ξ) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ)
    (I : Ideal (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {Φ})) (a : O)
    (hc : WittVector.teichmuller p a ∉ Ideal.span {ξ})
    (h1 : ∀ F : MvPowerSeries (Fin n) (WittVector p O), Ideal.Quotient.mk _ F ∈ I →
      ∀ (ε : Fin n → O) (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint Vp ε ψ → ∃ q : WittVector p O, ψ F - q * WittVector.teichmuller p a ∈ Ideal.span {ψ Φ})
    (h2 : ∃ F : MvPowerSeries (Fin n) (WittVector p O), Ideal.Quotient.mk _ F ∈ I ∧
      ∃ w : WittVector p O, WittVector.teichmuller p a - w * MvPowerSeries.constantCoeff F ∈ Ideal.span {ξ}) :
    I = Ideal.span {Ideal.Quotient.mk _ (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
      (WittVector.teichmuller p a))} := by
  subst hΦ
  have ha : a ≠ 0 := by
    rintro rfl
    apply hc
    rw [WittVector.teichmuller_zero]
    exact Ideal.zero_mem _
  set c := WittVector.teichmuller p a with hcdef
  set C := algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) c with hC
  have hdiv : ∀ F, Ideal.Quotient.mk _ F ∈ I → ∃ Q, F - Q * C ∈ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h} := by
    intro F hFI
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallIdeals.exists_mul_teichmuller_of_forall_ball_points Vp π₀ h hv a ha F (h1 F hFI)
  apply le_antisymm
  · intro x hx
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨Q, hQ⟩ := hdiv F hx
    have : Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h}) F =
        Ideal.Quotient.mk _ Q * Ideal.Quotient.mk _ C := by
      rw [← map_mul, Ideal.Quotient.eq]; exact hQ
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    obtain ⟨F0, hF0, w, hw⟩ := h2
    obtain ⟨Q0, hQ0⟩ := hdiv F0 hF0
    have h3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.constantCoeff_mem_span hQ0
    rw [hξ, map_sub, map_mul] at h3
    have hCc : MvPowerSeries.constantCoeff C = c := by
      rw [hC, ← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.constantCoeff_C]
    rw [hCc] at h3
    haveI : (Ideal.span {ξ}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).1 ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp ξ hD).2.1)
    have h4 : c * (1 - w * MvPowerSeries.constantCoeff Q0) ∈ Ideal.span {ξ} := by
      have e : c * (1 - w * MvPowerSeries.constantCoeff Q0) =
          (c - w * MvPowerSeries.constantCoeff F0) +
            w * (MvPowerSeries.constantCoeff F0 - MvPowerSeries.constantCoeff Q0 * c) := by ring
      rw [e]
      exact Ideal.add_mem _ hw (Ideal.mul_mem_left _ _ h3)
    have h5 : 1 - w * MvPowerSeries.constantCoeff Q0 ∈ Ideal.span {ξ} :=
      ((Ideal.IsPrime.mem_or_mem inferInstance h4).resolve_left hc)
    haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.isLocalRing_wittVector Vp
    have hξm : Ideal.span {ξ} ≤ maximalIdeal (WittVector p O) := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact (IsLocalRing.mem_maximalIdeal _).2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltQuotientNormality.not_isUnit_of_isDistinguished Vp hD)
    have h6 : IsUnit (w * MvPowerSeries.constantCoeff Q0) := by
      have hm := hξm h5
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hm
      rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (w * MvPowerSeries.constantCoeff Q0) with hh | hh
      · exact hh
      · exact absurd hh hm
    have hQu : IsUnit Q0 := by
      have h7 : IsUnit (MvPowerSeries.constantCoeff Q0) := isUnit_of_mul_isUnit_right h6
      exact MvPowerSeries.isUnit_iff_constantCoeff.2 h7
    have e0 : Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h}) F0 =
        Ideal.Quotient.mk _ Q0 * Ideal.Quotient.mk _ C := by
      rw [← map_mul, Ideal.Quotient.eq]; exact hQ0
    obtain ⟨u, hu⟩ := hQu.map (Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h}))
    have : Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h}) C =
        ↑u⁻¹ * Ideal.Quotient.mk (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h}) F0 := by
      rw [e0, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
    rw [SetLike.mem_coe, this]
    exact Ideal.mul_mem_left _ _ hF0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallIdeals.isLocallyPrincipal_comap_of_isBallPrincipal {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (j : χ.S →+* WittVector p O) (Jg : χ.S →+* MvPowerSeries (Fin χ.n) (WittVector p O)) (ρ : WittVector p O)
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension χ.C j Jg) [IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg ρ (χ.C.equation p))] {Y : Scheme.{u}}
    (l : Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg ρ (χ.C.equation p))) ⟶ Y) (K : Y.IdealSheafData)
    (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallIdeals.IsBallPrincipal Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ (χ.C.equation p)) (j (χ.C.equation p)) l K) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (K.comap l) := by
  obtain ⟨τ₀, hLift⟩ := hj.1
  obtain ⟨h, hh⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.equationEqDistinguishedPowerSeries Vp χ.C j τ₀ Jg hLift hG
  have hΦ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ (χ.C.equation p) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, τ₀ i ^ χ.C.α i) (MvPowerSeries.rescale (fun _ => ρ) h) := by
    show MvPowerSeries.rescale (fun _ => ρ) (Jg (χ.C.equation p)) = _
    rw [hh, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.rescale_Phi]
  have hξ : MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ (χ.C.equation p)) = j (χ.C.equation p) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltQuotientNormality.constantCoeff_powerSeriesEval, hG.1]
  obtain ⟨a, hc, hb, F0, hF0, w, hw⟩ := hK
  have hI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallIdeals.ideal_eq_span_teichmuller_of_ball_conditions Vp (∏ i, τ₀ i ^ χ.C.α i) (MvPowerSeries.rescale (fun _ => ρ) h) hLift.2.2
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ (χ.C.equation p)) hΦ (j (χ.C.equation p)) hξ hj.2
    (((K.comap l).ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.topAffineOpen _)).comap (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg ρ (χ.C.equation p)))).inv.hom) a hc
    hb ⟨F0, hF0, w, hw⟩
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.isEffectiveCartier_comap_of_principal l K _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.mk_algebraMap_mem_nonZeroDivisors _ _ hξ _ hc) hI

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallIdeals.kernel_ideals_locally_principal_of_ball_principal (p : ℕ) [Fact p.Prime] (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.RescaledQuotientNormalLocal.{u} p) (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallIdeals.KernelIdealsBallPrincipal.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.CentreIdealsCartierAtMovedPoint.{u} p := by
  intro Tr κ Er U x U0 χ M AA gv τ Tl g hx hoi O _ _ _ Vp χ' j' hU φ0 j Jg hL
  obtain ⟨hDom, -, -⟩ := hN Tr κ Er U x U0 χ M AA gv τ Tl g hx hoi O Vp χ' j' hU φ0 j Jg hL
  obtain ⟨h1, h2⟩ := hK Tr κ Er U x U0 χ M AA gv τ Tl g hx hoi O Vp χ' j' hU φ0 j Jg hL
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hj, -, hG, -⟩ := hL
  exact ⟨fun i hi l hl => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallIdeals.isLocallyPrincipal_comap_of_isBallPrincipal Vp χ j Jg _ hj hG l _ (h1 i hi l hl),
    fun i hi l hl => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallIdeals.isLocallyPrincipal_comap_of_isBallPrincipal Vp χ j Jg _ hj hG l _ (h2 i hi l hl)⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltBallIdeals.LocallyPrincipalKernels
