import Desingularization.FunctorialResolution.BlowupIdealPullback.PushedColumns
import Desingularization.FunctorialResolution.ChartRegularity.ChartMaps
import Desingularization.FunctorialResolution.Composition.ComposableNormalizedBlowups
import Desingularization.FunctorialResolution.GoodSetups.TraceCenterDefinitions
import Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.PushforwardAlgebra
import Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.PushforwardSheaves
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.AffineChartEquiv
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.NormalizedBlowupStage
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.Stages
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.StageProperties
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.Pushforward
open AlgebraicGeometry CategoryTheory

universe u

section

private lemma isIntegral_of_isDomain_globalSections (X : Scheme.{u}) [IsAffine X] [IsDomain Γ(X, ⊤)] : IsIntegral X := by
  have : IsIntegral (Spec Γ(X, ⊤)) := isIntegral_of_irreducibleSpace_of_isReduced _
  exact IsIntegral.of_isIso X.isoSpec.inv

private lemma map_ideal_chart_eq {X N : Scheme.{u}} [IsAffine X] [IsReduced X] [IsLocallyNoetherian X] [IsIntegral N]
    [IsLocallyNoetherian N] (π : N ⟶ X) (𝔞 : Ideal Γ(X, ⊤))
    (h : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup π (Scheme.IdealSheafData.ofIdealTop 𝔞)) {r : ℕ} (IS I : Ideal Γ(X, ⊤))
    (ID : Fin r → Ideal Γ(X, ⊤)) (K : X.IdealSheafData) (m : ℕ)
    (hK : K.comap π = (Scheme.IdealSheafData.ofIdealTop 𝔞).comap π ^ m * _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.traceCenterSheaf π IS ID I) (f : Γ(X, ⊤))
    (hf : f ∈ 𝔞) :
    (K.ideal ⟨⊤, isAffineOpen_top X⟩).map
        (algebraMap Γ(X, ⊤) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing Γ(X, ⊤)) 𝔞 f)) =
      Ideal.span {algebraMap Γ(X, ⊤) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing Γ(X, ⊤)) 𝔞 f) f} ^ m *
        _root_.Desingularization.FunctorialResolution.GoodSetups.traceProductIdeal (B := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing Γ(X, ⊤)) 𝔞 f) IS ID I := by
  obtain ⟨V', hV', Φ, hΦ⟩ := _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.exists_affine_chart_ringEquiv π 𝔞 h f hf
  have e1 := congrArg (fun 𝔍 : N.IdealSheafData => 𝔍.ideal ⟨V', hV'⟩) hK
  simp only [Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_pow, Pi.mul_apply,
    Pi.pow_apply] at e1
  rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ π ⟨⊤, isAffineOpen_top X⟩ ⟨V', hV'⟩
      (le_top.trans_eq (Scheme.Hom.preimage_top π).symm),
    _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ π ⟨⊤, isAffineOpen_top X⟩ ⟨V', hV'⟩
      (le_top.trans_eq (Scheme.Hom.preimage_top π).symm),
    _root_.AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop_ideal_top] at e1
  have hc : (Φ : Γ(N, V') →+* _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing Γ(X, ⊤)) 𝔞 f).comp
      (π.appLE ⊤ V' (le_top.trans_eq (Scheme.Hom.preimage_top π).symm)).hom =
      algebraMap Γ(X, ⊤) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing Γ(X, ⊤)) 𝔞 f) := RingHom.ext hΦ
  exact _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.map_eq_span_pow_mul _ _ _ hc _ 𝔞 _ m e1 _ (_root_.Desingularization.FunctorialResolution.ChartRegularity.map_chart_eq_span 𝔞 f hf) _
    ((_root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.map_traceCenterSheaf_chart π IS ID I V' hV' Φ _ hc).trans (_root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.traceProductIdeal_eq IS ID I).symm)

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.exists_traceCenter_chart_bound_of_proper {X N : Scheme.{u}} [IsAffine X] [IsNoetherian X] [IsReduced X] [IsDomain Γ(X, ⊤)]
    (π : N ⟶ X) [IsProper π] (𝔞 : Ideal Γ(X, ⊤))
    (hnd : IsNowhereDense ((Scheme.IdealSheafData.ofIdealTop 𝔞).support : Set X))
    (hnorm : ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x))
    (h : _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup π (Scheme.IdealSheafData.ofIdealTop 𝔞)) {r : ℕ} (IS I : Ideal Γ(X, ⊤))
    (ID : Fin r → Ideal Γ(X, ⊤)) : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ f ∈ 𝔞,
      Ideal.span {algebraMap Γ(X, ⊤) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing Γ(X, ⊤)) 𝔞 f) f} ^ m *
          _root_.Desingularization.FunctorialResolution.GoodSetups.traceProductIdeal (B := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing Γ(X, ⊤)) 𝔞 f) IS ID I ≤
        (_root_.Desingularization.FunctorialResolution.GoodSetups.traceCenterIdeal 𝔞 IS I ID m).map (algebraMap Γ(X, ⊤) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing Γ(X, ⊤)) 𝔞 f)) := by
  have : IsIntegral X := isIntegral_of_isDomain_globalSections X
  have : IsIntegral N := _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.isIntegral_of_normalizedBlowup π _ hnd h
  have : IsLocallyNoetherian N := LocallyOfFiniteType.isLocallyNoetherian π
  have hP : ∃ d₀ : ℕ, ∀ d ≥ d₀, (_root_.Desingularization.FunctorialResolution.Composition.composedIdeal π (Scheme.IdealSheafData.ofIdealTop 𝔞) (_root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.traceCenterSheaf π IS ID I) d).comap π =
      ((Scheme.IdealSheafData.ofIdealTop 𝔞).comap π) ^ d * _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.traceCenterSheaf π IS ID I :=
    _root_.Desingularization.FunctorialResolution.BlowupIdealPullback.exists_pullback_eq_pow_mul.{u} X N π _ _ hnd (fun x _ => hnorm x) h
  obtain ⟨d₀, hd⟩ := hP
  refine ⟨d₀, fun m hm f hf => ?_⟩
  rw [← map_ideal_chart_eq π 𝔞 h IS I ID _ m (hd m hm) f hf]
  refine Ideal.map_mono fun x hx => ?_
  simp only [_root_.Desingularization.FunctorialResolution.GoodSetups.traceCenterIdeal, Submodule.mem_iInf]
  intro g hg
  rw [Ideal.mem_comap, ← map_ideal_chart_eq π 𝔞 h IS I ID _ m (hd m hm) g hg]
  exact Ideal.mem_map_of_mem _ hx

end

section

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.exists_chart_le_traceCenterIdeal : _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterChartBound.{u} := by
  intro k _ _ p _ _ s j R W hW hdom 𝔞 hnorm hnd r IS I ID
  have := hW
  have := hdom
  have := W.variety.reduced
  have : IsNoetherian W.variety.X := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isNoetherian_variety W
  have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stage_isProper R W j
  obtain ⟨N, ν, hfin, -, -, hNBl⟩ := hnorm
  have := hfin
  exact _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.exists_traceCenter_chart_bound_of_proper (ν ≫ (R.tower W).p j) 𝔞 hnd (fun x => _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stalk_isDomain_isIntegrallyClosed W x) hNBl IS I ID

end

end Desingularization.FunctorialResolution.GoodSetups.TraceCenterPushforward.Pushforward
