import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.IdealComap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximalGeneralizations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.FlatPullbacks
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.PullbackOfNormalizedBlowup
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.BlowupStalkComparison
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.SingularLocusAndCenters
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.StageConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocallyCanonicalOfLocalization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

section

section

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.mem_support_comap_iff {X Y : Scheme.{u}} (J : Y.IdealSheafData) (f : X ⟶ Y) (x : X) :
    x ∈ (J.comap f).support ↔ f x ∈ J.support := by
  rw [Scheme.IdealSheafData.support_comap]; rfl

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.locally_canonical_of_localization : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.ResolutionLocalizes.{u} := by
  intro j R W w hw hN K I₀ Xp π hK hreg hEC hnorm hKI hIS
  have : Flat (W.X.fromSpecStalk w) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.flat_fromSpecStalk W.X w
  have : Flat (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.localizationToStage R W w) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.flat_pullback_fst _ _
  have : IsPreimmersion (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.localizationToStage R W w) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.isPreimmersion_pullback_fst _ _
  have : Flat (pullback.fst π (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.localizationToStage R W w)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.flat_pullback_fst _ _
  have : IsPreimmersion (pullback.fst π (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.localizationToStage R W w)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.isPreimmersion_pullback_fst _ _
  refine ⟨pullback π (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.localizationToStage R W w), pullback.snd π (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.localizationToStage R W w),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.isNormalizedBlowup_pullback_of_flat_preimmersion (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.localizationToStage R W w) π K hK, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isIso_stalkMap_of_flat_of_isPreimmersion (pullback.fst π (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.localizationToStage R W w)) x
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isRegularLocalRing_stalk_iff_of_isIso (pullback.fst π (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.localizationToStage R W w)) x).1 (hreg _)
  · rw [← Scheme.IdealSheafData.comap_comp, ← pullback.condition, Scheme.IdealSheafData.comap_comp]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.isEffectiveCartier_comap_of_flat _ _ hEC
  · intro x hx
    by_contra hxs
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.mem_support_comap_iff] at hxs
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isIso_stalkMap_of_flat_of_isPreimmersion (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.localizationToStage R W w) x
    exact hx (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.normal_stalk_of_isIso_stalkMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.localizationToStage R W w) x (hnorm _ hxs))
  · intro x hx
    rw [SetLike.mem_coe, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.mem_support_comap_iff] at hx ⊢
    exact hKI hx
  · intro x hx
    rw [SetLike.mem_coe, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.mem_support_comap_iff] at hx
    have h1 := hIS hx
    have hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.localizationToStage R W w ≫ (R.T W).p j = R.localSchemeToSpecStalk W w ≫ W.X.fromSpecStalk w :=
      pullback.condition
    have h2 : W.X.fromSpecStalk w (R.localSchemeToSpecStalk W w x) ∈ R.singularImage W := by
      rw [← Scheme.Hom.comp_apply, ← hc, Scheme.Hom.comp_apply]; exact h1
    have h3 : W.X.fromSpecStalk w (R.localSchemeToSpecStalk W w x) ⤳ w := by
      have : W.X.fromSpecStalk w (R.localSchemeToSpecStalk W w x) ∈ Set.range (W.X.fromSpecStalk w) := ⟨_, rfl⟩
      rw [Scheme.range_fromSpecStalk] at this
      exact this
    have h4 := hw.2 _ h2 h3
    exact (W.X.fromSpecStalk w).isEmbedding.injective (h4.trans Scheme.fromSpecStalk_closedPoint.symm)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocallyCanonicalOfLocalization
