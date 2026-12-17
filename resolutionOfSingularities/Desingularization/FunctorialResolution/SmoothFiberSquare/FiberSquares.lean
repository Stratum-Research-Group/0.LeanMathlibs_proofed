import Desingularization.FunctorialResolution.GenericPointsFlat
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.FaithfulLocalMaps
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.GenericSpans
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.TowerRuleMaps
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.SmoothFiberSquare.FiberSquares
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {k : Type u} [Field k] [PerfectField k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)

noncomputable def _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fiberSquare (hIP : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.InputSmoothPullback.{u}) (p : ℕ) [Fact p.Prime] [CharP k p] {X Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y X) :
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s := _root_.Desingularization.FunctorialResolution.SmoothDescent.fiberProductInput hIP p b b

noncomputable def _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst (hIP : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.InputSmoothPullback.{u}) (p : ℕ) [Fact p.Prime] [CharP k p] {X Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y X) : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fiberSquare hIP p b) Y :=
  ⟨pullback.fst b.morphism b.morphism, by
    have := b.smooth
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Smooth)
      (IsPullback.of_hasPullback b.morphism b.morphism).flip ‹_›, rfl, fun _ => rfl, rfl⟩

noncomputable def _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd (hIP : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.InputSmoothPullback.{u}) (p : ℕ) [Fact p.Prime] [CharP k p] {X Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y X) : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fiberSquare hIP p b) Y :=
  ⟨pullback.snd b.morphism b.morphism, by
    have := b.smooth
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Smooth)
      (IsPullback.of_hasPullback b.morphism b.morphism) ‹_›, by
    show pullback.snd b.morphism b.morphism ≫ Y.variety.s = pullback.fst b.morphism b.morphism ≫ Y.variety.s
    rw [← b.comp_structureMorphism, ← Category.assoc, ← pullback.condition, Category.assoc],
    fun n => by
      show pullback.fst b.morphism b.morphism ⁻¹' Y.boundary n = pullback.snd b.morphism b.morphism ⁻¹' Y.boundary n
      rw [b.boundary_eq_preimage]
      exact congrArg (fun g : pullback b.morphism b.morphism ⟶ X.variety.X => ⇑g ⁻¹' X.boundary n) pullback.condition,
    by
      show Y.ideal.comap (pullback.fst b.morphism b.morphism) = Y.ideal.comap (pullback.snd b.morphism b.morphism)
      rw [b.ideal_eq_comap, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, pullback.condition]⟩

lemma _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst_hom_eq_pullback_fst (hIP : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.InputSmoothPullback.{u}) (p : ℕ) [Fact p.Prime] [CharP k p] {X Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y X) :
    (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst hIP p b).morphism = pullback.fst b.morphism b.morphism := rfl

lemma _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd_hom_eq_pullback_snd (hIP : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.InputSmoothPullback.{u}) (p : ℕ) [Fact p.Prime] [CharP k p] {X Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y X) :
    (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b).morphism = pullback.snd b.morphism b.morphism := rfl

lemma _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst_comp_eq_snd_comp (hIP : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.InputSmoothPullback.{u}) (p : ℕ) [Fact p.Prime] [CharP k p] {X Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y X) :
    (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst hIP p b).morphism ≫ b.morphism = (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b).morphism ≫ b.morphism := pullback.condition

lemma _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.isGen_fiberSquare_of_minimal (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) (hIP : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.InputSmoothPullback.{u}) (p : ℕ) [Fact p.Prime] [CharP k p] {X Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y X) (y : Y.variety.X)
    (hy : R.IsGenericUnresolvedPoint Y y) (z : (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fiberSquare hIP p b).variety.X) (hz : (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst hIP p b).morphism z = y)
    (hmin : ∀ z' : (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fiberSquare hIP p b).variety.X, (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst hIP p b).morphism z' = y → z' ⤳ z → z' = z) : R.IsGenericUnresolvedPoint (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fiberSquare hIP p b) z := by
  have := (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst hIP p b).smooth
  show z ∈ R.unresolvedLocus _ ∧ ∀ x ∈ R.unresolvedLocus _, x ⤳ z → x = z
  rw [R.sing_eq_preimage hGS (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst hIP p b)]
  exact (_root_.Desingularization.FunctorialResolution.generic_points_preimage_iff_of_flat _ _ (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst hIP p b).morphism (R.unresolvedLocus Y) z).2
    ⟨by rw [hz]; exact hy, fun y' hy' hsp ↦ hmin y' (hy'.trans hz) hsp⟩

lemma _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.localMapAt_fst_comp_localMapAt_eq (hIP : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.InputSmoothPullback.{u}) (p : ℕ) [Fact p.Prime] [CharP k p] {X Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y X) (y : Y.variety.X) (ξ : X.variety.X)
    (hb : b.morphism y = ξ) (z : (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fiberSquare hIP p b).variety.X) (hc : (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst hIP p b).morphism z = y) (hd : (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b).morphism z = y) :
    R.localStageMapOfEq (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst hIP p b) z y hc ≫ R.localStageMapOfEq b y ξ hb = R.localStageMapOfEq (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b) z y hd ≫ R.localStageMapOfEq b y ξ hb := by
  rw [← R.localMapAt_comp (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst hIP p b) b z y ξ hc hb, ← R.localMapAt_comp (_root_.Desingularization.FunctorialResolution.SmoothFiberSquare.snd hIP p b) b z y ξ hd hb]
  exact R.localMapAt_congr _ _ (by simp only [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom.comp_f]; exact _root_.Desingularization.FunctorialResolution.SmoothFiberSquare.fst_comp_eq_snd_comp hIP p b) z ξ _ _

end

end Desingularization.FunctorialResolution.SmoothFiberSquare.FiberSquares
