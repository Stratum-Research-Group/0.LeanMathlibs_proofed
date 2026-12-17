import Desingularization.FunctorialResolution.EssFiniteTypeNormalization.FinitenessOfNormalization
import Desingularization.FunctorialResolution.EssFiniteTypeNormalization.IntegralClosureFiniteness
import Desingularization.FunctorialResolution.FunctorialBlowupTower.FaithfullyFlatLocalMaps
import Desingularization.FunctorialResolution.GenericPoints.Specialization
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.StageProperties
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.TowerRuleMaps
import Desingularization.FunctorialResolution.RegularityAlongSmooth.StalksAndLocalizations
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.LocalStageSchemes.LocalStageSchemes
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalStageSchemes.isProper_toSpecStalk (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) : IsProper (R.localStageToSpecStalk W w) := by
  haveI := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isProper_stage R W j
  unfold _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.localStageToSpecStalk
  exact MorphismProperty.of_isPullback (P := @IsProper) (IsPullback.of_hasPullback _ _) inferInstance

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalStageSchemes.isNoetherian_and_isReduced (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) : IsNoetherian (R.localStage W w) ∧ IsReduced (R.localStage W w) := by
  have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isNoetherian_variety W
  have := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isReduced_stage R W j
  have hp := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalStageSchemes.isProper_toSpecStalk R W w
  refine ⟨?_, ?_⟩
  · have : IsLocallyNoetherian (R.localStage W w) :=
      LocallyOfFiniteType.isLocallyNoetherian (R.localStageToSpecStalk W w)
    have : CompactSpace (R.localStage W w) :=
      QuasiCompact.compactSpace_of_compactSpace (R.localStageToSpecStalk W w)
    exact {}
  · have hst : ∀ z : R.localStage W w, _root_.IsReduced ((R.localStage W w).presheaf.stalk z) := by
      intro z
      have hi := _root_.Desingularization.FunctorialResolution.RegularityAlongSmooth.localization_stalk_iso _ _ ((R.tower W).p j) w z
      let e := (asIso ((pullback.fst ((R.tower W).p j)
        (W.variety.X.fromSpecStalk w)).stalkMap z)).commRingCatIsoToRingEquiv
      exact isReduced_of_injective e.symm.toRingHom e.symm.injective
    exact isReduced_of_isReduced_stalk _

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalStageSchemes.normalization_finite [PerfectField k] (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) (U : (R.localStage W w).affineOpens) :
    Module.Finite Γ(R.localStage W w, U.1) (integralClosure Γ(R.localStage W w, U.1) (FractionRing Γ(R.localStage W w, U.1))) := by
  haveI : IsReduced (R.localStage W w) := (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalStageSchemes.isNoetherian_and_isReduced R W w).2
  haveI : IsProper (R.localStageToSpecStalk W w) := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalStageSchemes.isProper_toSpecStalk R W w
  haveI := W.variety.lft
  let O := W.variety.X.presheaf.stalk w
  let φ : O →+* Γ(R.localStage W w, U.1) :=
    ((R.localStageToSpecStalk W w).appLE ⊤ U.1 (by simp)).hom.comp (Scheme.ΓSpecIso O).inv.hom
  have hφ : φ.FiniteType :=
    RingHom.FiniteType.comp
      (HasRingHomProperty.appLE (P := @LocallyOfFiniteType) (R.localStageToSpecStalk W w) inferInstance
        ⟨⊤, isAffineOpen_top _⟩ U (by simp))
      (RingHom.FiniteType.of_surjective _ (_root_.Desingularization.FunctorialResolution.EssFiniteTypeNormalization.surjective_ΓSpecIso_inv O))
  obtain ⟨U₀, hU₀, hw, -⟩ := exists_isAffineOpen_mem_and_subset (x := w) (U := ⊤) (by simp)
  let α : k →+* Γ(W.variety.X, U₀) :=
    (W.variety.s.appLE ⊤ U₀ (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  have hα : α.FiniteType :=
    RingHom.FiniteType.comp
      (HasRingHomProperty.appLE (P := @LocallyOfFiniteType) W.variety.s inferInstance
        ⟨⊤, isAffineOpen_top _⟩ ⟨U₀, hU₀⟩ (by simp))
      (RingHom.FiniteType.of_surjective _ (_root_.Desingularization.FunctorialResolution.EssFiniteTypeNormalization.surjective_ΓSpecIso_inv _))
  letI := W.variety.X.presheaf.algebra_section_stalk (⟨w, hw⟩ : U₀)
  haveI hloc : IsLocalization.AtPrime (W.variety.X.presheaf.stalk w) (hU₀.primeIdealOf ⟨w, hw⟩).asIdeal :=
    hU₀.isLocalization_stalk ⟨w, hw⟩
  let β : Γ(W.variety.X, U₀) →+* O := algebraMap Γ(W.variety.X, U₀) (W.variety.X.presheaf.stalk w)
  have hβ : ∀ o : O, ∃ b s : Γ(W.variety.X, U₀), IsUnit (β s) ∧ o * β s = β b := by
    intro o
    obtain ⟨⟨b, s⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (hU₀.primeIdealOf ⟨w, hw⟩).asIdeal.primeCompl o
    exact ⟨b, s, IsLocalization.map_units _ s, IsLocalization.mk'_spec _ b s⟩
  letI : Algebra k Γ(R.localStage W w, U.1) := ((φ.comp β).comp α).toAlgebra
  exact _root_.Desingularization.FunctorialResolution.EssFiniteTypeNormalization.finite_integralClosure_of_essFiniteType k _ (_root_.Desingularization.FunctorialResolution.EssFiniteTypeNormalization.essFiniteType_of_finiteType_comp_localization α β φ hα hφ hβ)

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalStageSchemes.map_isPullback {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (w : W.variety.X) :
    IsPullback (R.localStageMap a w) (pullback.snd _ _) (pullback.snd _ _) (Spec.map (a.morphism.stalkMap w)) := by
  have outer := (IsPullback.of_hasPullback ((R.tower W).p j) (W.variety.X.fromSpecStalk w)).paste_horiz
    (R.map_isPullback_unique a j).1
  have h1 : R.localStageMap a w ≫ pullback.fst _ _ = pullback.fst _ _ ≫ R.stageMap a j :=
    pullback.lift_fst _ _ _
  have h2 : Spec.map (a.morphism.stalkMap w) ≫ V.variety.X.fromSpecStalk (a.morphism w) =
      W.variety.X.fromSpecStalk w ≫ a.morphism :=
    Scheme.SpecMap_stalkMap_fromSpecStalk a.morphism
  rw [← h1, ← h2] at outer
  exact outer.of_right (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalStageSchemes.isAffineHom_map {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (w : W.variety.X) : IsAffineHom (R.localStageMap a w) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
    (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalStageSchemes.map_isPullback R a w).flip inferInstance

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.LocalStageSchemes.LocalStageSchemes
