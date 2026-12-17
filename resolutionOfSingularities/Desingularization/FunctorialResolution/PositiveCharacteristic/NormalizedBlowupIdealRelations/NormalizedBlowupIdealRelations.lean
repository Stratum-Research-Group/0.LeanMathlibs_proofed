import Desingularization.FunctorialResolution.BlowupLifting.EffectiveCartierPowers
import Desingularization.FunctorialResolution.CanonicityOfNormalization
import Desingularization.FunctorialResolution.Ingredients.ColonIntegralClosure
import Desingularization.FunctorialResolution.IntegralClosureOfIdeals.AwayCover
import Desingularization.FunctorialResolution.IntegralClosureOfIdeals.EssentiallySmoothStalks
import Desingularization.FunctorialResolution.NormalizedBlowupOfIntegralClosurePowers
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalStageSchemes.LocalStageSchemes
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.RelativeIntegralClosure.PreservationOnCharts
import Desingularization.FunctorialResolution.RelativeIntegralClosure.RelativeIntrinsicIdeal
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.InvariantLocalIdeals
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.ResolutionByOneBlowup.ResolutionByOneBlowup
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedBlowupIdealRelations.NormalizedBlowupIdealRelations
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedBlowupIdealRelations.integral_closure_relation_comap_localStageMap {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X)
    (y : Y.variety.X) (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W) (ha : a.morphism y = w) (J I₀ K Lb : (R.localStage W w).IdealSheafData) (s' d : ℕ)
    (hJ : _root_.Desingularization.FunctorialResolution.Ingredients.IsPowMulIntegralClosureColonPow J I₀ K Lb s' d) :
    _root_.Desingularization.FunctorialResolution.Ingredients.IsPowMulIntegralClosureColonPow (J.comap (R.localStageMapOfEq a y w ha)) (I₀.comap (R.localStageMapOfEq a y w ha))
      (K.comap (R.localStageMapOfEq a y w ha)) (Lb.comap (R.localStageMapOfEq a y w ha)) s' d := by
  subst ha
  change _root_.Desingularization.FunctorialResolution.Ingredients.IsPowMulIntegralClosureColonPow (J.comap (R.localStageMap a y)) (I₀.comap (R.localStageMap a y)) (K.comap (R.localStageMap a y))
    (Lb.comap (R.localStageMap a y)) s' d
  obtain ⟨hYn, hYr⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalStageSchemes.isNoetherian_and_isReduced R Y y
  obtain ⟨hXn, hXr⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalStageSchemes.isNoetherian_and_isReduced R W (a.morphism y)
  haveI := a.smooth
  haveI : IsAffineHom (R.localStageMap a y) := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalStageSchemes.isAffineHom_map R a y
  have H := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalStageSchemes.map_isPullback R a y
  set iY := pullback.snd ((R.tower Y).p j) (Y.variety.X.fromSpecStalk y)
  have hWeq : ∀ U : (R.localStage W (a.morphism y)).affineOpens,
      R.localStageMap a y ⁻¹ᵁ (U : (R.localStage W (a.morphism y)).Opens) ⊓ iY ⁻¹ᵁ ⊤ = R.localStageMap a y ⁻¹ᵁ U := by
    intro U
    rw [inf_eq_left]
    intro x _
    show iY x ∈ (⊤ : (Spec (Y.variety.X.presheaf.stalk y)).Opens)
    trivial
  refine _root_.Desingularization.FunctorialResolution.RelativeIntegralClosure.isRelativeIntrinsicIdeal_comap_of (R.localStageMap a y) (fun U => R.localStageMap a y ⁻¹ᵁ U ⊓ iY ⁻¹ᵁ ⊤)
    (fun U => inf_le_left) (fun U => by rw [hWeq]; exact U.2.preimage _) ?_ ?_ J I₀ K Lb s' d hJ
  · intro y'
    obtain ⟨U, hU, hmem, -⟩ := exists_isAffineOpen_mem_and_subset (x := R.localStageMap a y y')
      (U := (⊤ : (R.localStage W (a.morphism y)).Opens)) trivial
    refine ⟨⟨U, hU⟩, ?_⟩
    rw [hWeq]
    exact hmem
  · intro U
    haveI := IsLocallyNoetherian.component_noetherian U
    exact _root_.Desingularization.FunctorialResolution.RelativeIntegralClosure.preservesIntegralClosure_appLE_of_isPullback H U (_root_.Desingularization.FunctorialResolution.IntegralClosureOfIdeals.isEssentiallySmooth_specMap_appLE _ (_root_.Desingularization.FunctorialResolution.IntegralClosureOfIdeals.isEssentiallySmooth_stalkMap a.morphism y) _)

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedBlowupIdealRelations.isBlowupAlong_iff {X X' : Scheme.{u}} (π : X' ⟶ X) (I : X.IdealSheafData) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π I ↔ _root_.Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π I := Iff.rfl

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedBlowupIdealRelations.isBlowupAlong_mul_of_isLocallyPrincipal {X X' : Scheme.{u}} {π : X' ⟶ X} {I₀ a : X.IdealSheafData}
    (hEC : _root_.Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor (I₀.comap π)) (h : _root_.Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π a) :
    _root_.Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π (I₀ * a) := by
  refine ⟨?_, fun T g hg => ?_⟩
  · rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul]
    exact _root_.Desingularization.FunctorialResolution.BlowupLifting.isEffectiveCartier_mul hEC h.1
  · rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul] at hg
    exact h.2 T g (_root_.Desingularization.FunctorialResolution.BlowupLifting.isEffectiveCartier_right_of_mul hg)

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedBlowupIdealRelations.normalized_blowup_ideal_relation : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalizedBlowupCenterComparison.{u} := by
  intro k _ _ p _ _ s j R W w hw K Lb I₀ Xp π _ _ KK hπ hK hreg hEC hL hKL hKKs hnn hI₀ hKinv hLinv hI₀inv
  obtain ⟨hN, hR⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalStageSchemes.isNoetherian_and_isReduced R W w
  have := hN
  have := hR
  obtain ⟨a, s', d, hbl, hsupp, hint⟩ := _root_.Desingularization.FunctorialResolution.NormalizedBlowupIdeals.exists_isBlowup_pow_mul_integralClosure _root_.Desingularization.FunctorialResolution.normalizedBlowup_integralClosure_pow _root_.Desingularization.FunctorialResolution.normalization_canonical π K Lb I₀ KK hK hπ hEC hL
    hKL hnn (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalStageSchemes.normalization_finite R W w)
  have haI : (a.support : Set (R.localStage W w)) ⊆ I₀.support := by
    refine hsupp.trans (closure_minimal ?_ I₀.support.isClosed)
    rintro _ ⟨n, hn, rfl⟩
    rcases hn with h | h
    · exact h
    · have := hKKs h
      rw [hI₀]
      simpa [Scheme.Hom.comp_base] using this
  refine ⟨I₀ * a, (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedBlowupIdealRelations.isBlowupAlong_iff _ _).2 (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedBlowupIdealRelations.isBlowupAlong_mul_of_isLocallyPrincipal hEC hbl), ?_, ?_⟩
  · rw [Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup]
    exact Set.union_eq_left.mpr haI
  · intro Y y hy a' b' ha hb
    have h1 := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedBlowupIdealRelations.integral_closure_relation_comap_localStageMap R W Y w y a' ha a I₀ K Lb s' d hint
    have h2 := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedBlowupIdealRelations.integral_closure_relation_comap_localStageMap R W Y w y b' hb a I₀ K Lb s' d hint
    rw [hKinv Y y hy a' b' ha hb, hLinv Y y hy a' b' ha hb, hI₀inv Y y hy a' b' ha hb] at h1
    have ha' : a.comap (R.localStageMapOfEq a' y w ha) = a.comap (R.localStageMapOfEq b' y w hb) :=
      Scheme.IdealSheafData.ext (funext fun U => SetLike.coe_injective ((h1 U).trans (h2 U).symm))
    rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul, ha', hI₀inv Y y hy a' b' ha hb]

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedBlowupIdealRelations.NormalizedBlowupIdealRelations
