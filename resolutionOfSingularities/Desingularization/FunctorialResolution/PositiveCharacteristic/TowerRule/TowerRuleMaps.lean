import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.TowerRuleMaps
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {k : Type u} [Field k] {s : ℕ}

section

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom.id (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom V V :=
  ⟨𝟙 _, inferInstance, Category.id_comp _, fun _ => rfl, (Scheme.IdealSheafData.comap_id _).symm⟩

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom.comp {X Y Z : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (c : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Z Y) (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y X) : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Z X :=
  ⟨c.morphism ≫ a.morphism, by have := c.smooth; have := a.smooth; infer_instance,
    by rw [Category.assoc, a.comp_structureMorphism, c.comp_structureMorphism],
    fun n => by rw [c.boundary_eq_preimage, a.boundary_eq_preimage]; rfl,
    by rw [c.ideal_eq_comap, a.ideal_eq_comap, Scheme.IdealSheafData.comap_comp]⟩

@[simp] lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom.id_f (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) : (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom.id V).morphism = 𝟙 _ := rfl

@[simp] lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom.comp_f {X Y Z : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (c : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Z Y) (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y X) : (c.comp a).morphism = c.morphism ≫ a.morphism := rfl

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom.ext_of_f_eq {W V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} {a b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V} (h : a.morphism = b.morphism) : a = b := by
  cases a; cases b; cases h; rfl

end

section

variable {j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.map_isPullback_unique {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (i : ℕ) :
    IsPullback (R.stageMap a i) ((R.tower W).p i) ((R.tower V).p i) a.morphism ∧
      ∀ h : (R.tower W).Y i ⟶ (R.tower V).Y i, h ≫ (R.tower V).p i = (R.tower W).p i ≫ a.morphism → h = R.stageMap a i :=
  ⟨(Classical.choose_spec (R.tower_pullback V W a) i).1, (Classical.choose_spec (R.tower_pullback V W a) i).2.1⟩

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.map_comp_projection {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (i : ℕ) :
    R.stageMap a i ≫ (R.tower V).p i = (R.tower W).p i ≫ a.morphism := (R.map_isPullback_unique a i).1.w

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.map_comp {X Y Z : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (c : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Z Y) (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y X) (i : ℕ) :
    R.stageMap (c.comp a) i = R.stageMap c i ≫ R.stageMap a i := by
  symm
  apply (R.map_isPullback_unique (c.comp a) i).2
  rw [Category.assoc, R.map_comp_projection, ← Category.assoc, R.map_comp_projection, Category.assoc, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom.comp_f]

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.localMapAt_eq_localMap {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (w : W.variety.X) : R.localStageMapOfEq a w (a.morphism w) rfl = R.localStageMap a w := rfl

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.localMap_comp {X Y Z : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (c : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Z Y) (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y X) (z : Z.variety.X) :
    R.localStageMap (c.comp a) z = R.localStageMap c z ≫ R.localStageMap a (c.morphism z) := by
  apply pullback.hom_ext
  · refine (pullback.lift_fst _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg _ (pullback.lift_fst _ _ _).symm)
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ R.stageMap a j) (pullback.lift_fst _ _ _).symm)
    rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.map_comp]
    exact (Category.assoc _ _ _).symm
  · refine (pullback.lift_snd _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg _ (pullback.lift_snd _ _ _).symm)
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ _) (pullback.lift_snd _ _ _).symm)
    have hsm : Spec.map ((c.comp a).morphism.stalkMap z) =
        Spec.map (c.morphism.stalkMap z) ≫ Spec.map (a.morphism.stalkMap (c.morphism z)) := by
      rw [← Spec.map_comp, ← Scheme.Hom.stalkMap_comp]
      rfl
    rw [hsm]
    exact (Category.assoc _ _ _).symm

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.localMapAt_comp {X Y Z : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (c : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Z Y) (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y X) (z : Z.variety.X) (y : Y.variety.X) (ξ : X.variety.X)
    (hc : c.morphism z = y) (ha : a.morphism y = ξ) :
    R.localStageMapOfEq (c.comp a) z ξ (by show a.morphism (c.morphism z) = ξ; rw [hc, ha]) =
      R.localStageMapOfEq c z y hc ≫ R.localStageMapOfEq a y ξ ha := by
  subst hc ha
  exact R.localMap_comp c a z

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.localMapAt_congr {V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (a b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (hab : a.morphism = b.morphism) (w : W.variety.X) (ξ : V.variety.X)
    (ha : a.morphism w = ξ) (hb : b.morphism w = ξ) : R.localStageMapOfEq a w ξ ha = R.localStageMapOfEq b w ξ hb := by
  cases _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom.ext_of_f_eq hab; rfl

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.localIdeal_comap_comp {V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} {ξ : V.variety.X} (D : R.LocalBlowupDatum V ξ) {W W' : Scheme.{u}} (g : W ⟶ W')
    (β : W' ⟶ R.localStage V ξ) : D.center.comap (g ≫ β) = (D.center.comap β).comap g :=
  Scheme.IdealSheafData.comap_comp _ _ _

section

variable {R} {V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} {ξ : V.variety.X} (D : R.LocalBlowupDatum V ξ)

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.LocalBlowupDatum.lift {W : Scheme.{u}} (g : W ⟶ R.localStage V ξ) (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (D.center.comap g)) : W ⟶ D.blowupScheme :=
  Classical.choose (D.isBlowup.2 W g hg).exists

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.LocalBlowupDatum.lift_proj {W : Scheme.{u}} (g : W ⟶ R.localStage V ξ) (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (D.center.comap g)) :
    D.lift g hg ≫ D.proj = g :=
  Classical.choose_spec (D.isBlowup.2 W g hg).exists

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.LocalBlowupDatum.lift_unique {W : Scheme.{u}} (g : W ⟶ R.localStage V ξ) (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (D.center.comap g))
    (h : W ⟶ D.blowupScheme) (hh : h ≫ D.proj = g) : h = D.lift g hg :=
  (D.isBlowup.2 W g hg).unique hh (D.lift_proj g hg)

end

end

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.TowerRuleMaps
