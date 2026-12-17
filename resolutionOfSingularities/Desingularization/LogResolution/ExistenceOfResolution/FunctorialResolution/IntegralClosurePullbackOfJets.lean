import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.AdaptedStrictCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.UntiltIdealNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePullback.UnitIdealNorm
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegrallyClosedPullback.SmoothPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.AdaptedImagePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.FunctionNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.ImagePointsOnCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.SpecialBoundaryPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.ValuationIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.ImagePointComposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.PullbackConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.ColoredStrictCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.FirstStageInUnitBall
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.ChartIndependence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.ExistenceOfWindowIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePullbackOfJets
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NNReal

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.pullback_integral_closure_of_jet_pullback (p : ℕ) [Fact p.Prime] (hJP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantsRootedSetupPullback.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.IdealPairConditionComap.{u} p := by
  intro Er Er' f' hf' hr0 hc N h hN2 hhN s X X' g ρ ρ' hg hcomm hπX hloc Ka Kb hK
  have hS := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.exists_strict_chart p
  have hA := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_adapted_strict_chart p
  obtain ⟨⟨hsm, hπg, -⟩, -, -, -⟩ := hg
  have : Smooth g := hsm
  have : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) :=
    IsLocalization.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
      (isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm)
  have : LocallyOfFiniteType X.str := X.crs.2.1
  have : IsLocallyNoetherian X.V := LocallyOfFiniteType.isLocallyNoetherian X.str
  have hIN : (Er.idealSupParamPow N).comap ρ = (Er.paramPowIdeal N).comap ρ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePullback.idealSheaf_eq_of_locally_eq _ _ hloc
  have hle : Er.I.comap ρ ≤ (Er.paramPowIdeal N).comap ρ :=
    hIN ▸ Scheme.IdealSheafData.comap_mono ρ (le_sup_left : Er.I ≤ Er.idealSupParamPow N)
  have hπ' : Er'.boundaryIdeal = Er.boundaryIdeal.comap f' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePullback.boundary_comap_of_setup_morphism hf'
  have hπW : X'.π = Er.boundaryIdeal.comap (g ≫ ρ) := by
    rw [hπg, hπX, Scheme.IdealSheafData.comap_comp]
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegrallyClosedPullback.integrallyClosed_comap_of_smooth g Ka hK.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegrallyClosedPullback.integrallyClosed_comap_of_smooth g Kb hK.2.1, ?_, ?_, ?_⟩
  · rw [hπg, Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap]
    exact fun x hx => hK.2.2.1 hx
  · rw [hπg, Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap]
    exact fun x hx => hK.2.2.2.1 hx
  intro O _ _ _ Vp hAC hSF χ' j' χ j hs hj' hj hTa hI
  obtain ⟨χa, ja, hsa, hja, hTaa, hfa⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.exists_adapted_image_point hS hA Er f' Er'.boundaryIdeal hπ' Er'.colorDivisor Vp hAC hSF χ hs j hj
  have hIa : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage (g ≫ ρ) χ' j' χa ja := by
    rw [← hcomm]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.isImagePoint_comp hI hfa
  obtain ⟨x, -, hxZ, hmove⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.exists_special_point_in_boundary Vp hAC hSF (g ≫ ρ) Er.boundaryIdeal X'.π hπW χ' j' hj' χa ja hja hsa.1 hIa
  obtain ⟨χ₀, L₀, γ₀, hsL₀, hoi₀, hz₀, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.exists_strict_chart_with_colors p hS s X' ⊤ _ trivial hxZ
  have := hoi₀
  obtain ⟨j₀, hCh₀, hSame₀, hI₀⟩ := hmove χ₀ hz₀ hsL₀.2.2.2.2.1
  have hs₀ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.isStrict_of_isStrictL hsL₀
  obtain ⟨x₀, hsp₀, hx₀⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.exists_center_mem_boundary Vp χ₀ X'.π X'.B hs₀ j₀ hCh₀
  have hz₁ : g.base ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ₀ j₀).base x₀) ∈ (X.π.support : Set X.V) := by
    rw [hπg, Scheme.IdealSheafData.support_comap] at hx₀
    exact hx₀
  obtain ⟨χ₁, L₁, γ₁, hsL₁, hoi₁, hr₁, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.exists_strict_chart_with_colors p hS s X ⊤ _ trivial hz₁
  have := hoi₁
  obtain ⟨j₁, hCh₁, hI₁⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.exists_image_untilt_point_on_chart Vp hAC hSF g X.π X'.π hπg X'.B χ₀ hs₀ j₀ hCh₀ x₀ hsp₀ χ₁ hr₁ hsL₁.2.2.2.2.1
  have hI₁a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage ρ χ₁ j₁ χa ja := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.isImagePoint_of_comp hI₁ hI₀
  obtain ⟨k1, k2⟩ := hK.2.2.2.2 O Vp hAC hSF χ₁ j₁ χa ja hsa hCh₁ hja hTaa hI₁a
  have hn : ∀ K : X.V.IdealSheafData, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ' j' (K.comap g) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ₁ j₁ K := fun K => by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ideal_norm_chart_independent p X'.V (K.comap g) O Vp χ₀ χ' j₀ j' hCh₀ hj' hSame₀]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.untiltIdealNorm_comap Vp g K χ₀ j₀ χ₁ j₁ hI₁
  have hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormBoundedByFunctionPow Vp χa ja Er.I Er.boundaryFunction N := by
    obtain ⟨Tl, hTl, -⟩ := id hTaa
    have hpow := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.liftFunction_pow χa hTl (N - 1)
    have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χa ja Er.I ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χa ja (Er.paramPowIdeal N) := by
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.untiltIdealNorm_comap Vp ρ Er.I χ₁ j₁ χa ja hI₁a,
        ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.untiltIdealNorm_comap Vp ρ (Er.paramPowIdeal N) χ₁ j₁ χa ja hI₁a]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.untiltIdealNorm_mono Vp χ₁ j₁ hle
    have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χa ja (Er.paramPowIdeal N) ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (ja (χa.C.equation p)) (ja (Tl ^ (N - 1))) : ℝ) :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.untiltIdealNorm_span_le Vp χa ja (Er.boundaryFunction ^ (N - 1)) hpow
    have h3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (ja (χa.C.equation p)) (ja (Tl ^ (N - 1))) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χa ja Er.boundaryFunction ^ (N - 1) := by
      rw [map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltNorm_pow Vp hja.2]
      exact pow_le_pow_left₀ (by positivity) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.untiltNorm_lift_le_functionNorm Vp χa ja Er.boundaryFunction hTl) _
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormBoundedByFunctionPow
    exact h1.trans (h2.trans (by exact_mod_cast h3))
  rw [hn Ka, hn Kb, k1, k2]
  rcases hc with hc | hc
  · obtain ⟨-, hJ, -⟩ := hJP Er Er' f' hf' hr0 hc N h hhN O Vp χ j χa ja hs hsa hj hja hTa hTaa hfa
    obtain ⟨e1, e2⟩ := hJ hU
    rw [hc]
    exact ⟨congrArg _ e1.symm, congrArg _ e2.symm⟩
  · exfalso
    have h1 : (1 : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χa ja Er.I := by
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.untiltIdealNorm_comap Vp f' Er.I χ j χa ja hfa, ← hf'.2.2.2, hc]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePullback.one_le_norm_of_unit_ideal Vp χ j hj
    have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χa ja Er.boundaryFunction ^ (N - 1) < 1 :=
      pow_lt_one₀ zero_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.functionNorm_boundary_lt_one Vp Er χa hsa ja hja) (by omega)
    have h3 : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χa ja Er.boundaryFunction ^ (N - 1) : ℝ≥0) : ℝ) < 1 := by exact_mod_cast h2
    have h4 := hU
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormBoundedByFunctionPow at h4
    linarith

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePullbackOfJets
