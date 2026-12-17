import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.IsoOfNormalizedBlowups
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.SingularLocusAndCenters
import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.LocalizationFactorization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

section

variable {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.isLocallyNoetherian_spec_int : IsLocallyNoetherian (Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}) := by
  have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.isProper_tower_stage_projection (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : IsProper ((R.T V).p j) := by
  obtain ⟨_, _, h⟩ := R.ok V
  exact (h j).2.2.2.1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.isLocallyNoetherian_tower_stage (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : IsLocallyNoetherian ((R.T V).Y j) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.isProper_tower_stage_projection R V
  have := V.lft
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.isLocallyNoetherian_spec_int.{u}
  have : IsLocallyNoetherian V.X := LocallyOfFiniteType.isLocallyNoetherian V.s
  exact LocallyOfFiniteType.isLocallyNoetherian ((R.T V).p j)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.isPullback_tower_map {W Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y W) :
    IsPullback (R.map a j) ((R.T Y).p j) ((R.T W).p j) a.f :=
  (Classical.choose_spec (R.func W Y a) j).1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.etale_tower_map_of_etale {W Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y W) (ha : Etale a.f) : Etale (R.map a j) :=
  MorphismProperty.of_isPullback (P := @Etale) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.isPullback_tower_map R a).flip ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.localization_map_comp_projection {W Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y W) (y : Y.X) (w : W.X) (h : a.f y = w) :
    R.localSchemeMapOfEq a y w h ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.localizationToStage R W w = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.localizationToStage R Y y ≫ R.map a j := by
  subst h
  show R.localSchemeMap a y ≫ pullback.fst _ _ = _
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.localSchemeMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.localizationToStage, pullback.map]
  exact pullback.lift_fst _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.localization_projection_factors_through_preimage (Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (y : Y.X) (O : Y.X.Opens) (hy : y ∈ O) :
    ∃ g : R.localScheme Y y ⟶ ((R.T Y).p j ⁻¹ᵁ O : Scheme.{u}), g ≫ ((R.T Y).p j ⁻¹ᵁ O).ι = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.localizationToStage R Y y := by
  have hpt : ∀ z : ↥(pullback ((R.T Y).p j) (Y.X.fromSpecStalk y)),
      (R.T Y).p j (pullback.fst ((R.T Y).p j) (Y.X.fromSpecStalk y) z) ∈ O := by
    intro z
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    have hs : Y.X.fromSpecStalk y (pullback.snd ((R.T Y).p j) (Y.X.fromSpecStalk y) z) ⤳ y := by
      have : Y.X.fromSpecStalk y (pullback.snd ((R.T Y).p j) (Y.X.fromSpecStalk y) z) ∈
          Set.range (Y.X.fromSpecStalk y) := ⟨_, rfl⟩
      rwa [Scheme.range_fromSpecStalk] at this
    exact hs.mem_open O.isOpen hy
  have H : Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.localizationToStage R Y y) ⊆ Set.range ((R.T Y).p j ⁻¹ᵁ O).ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hpt z
  exact ⟨IsOpenImmersion.lift _ _ H, IsOpenImmersion.lift_fac _ _ _⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupUniqueness.LocalizationFactorization
