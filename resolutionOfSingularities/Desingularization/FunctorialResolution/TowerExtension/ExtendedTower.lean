import Desingularization.FunctorialResolution.TowerExtension.NonRegularLocus
import Desingularization.FunctorialResolution.BlowupFlatPullback
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.SingleBlowup.BlowupResolutions Desingularization.Functorial

universe u

namespace Desingularization.FunctorialResolution.TowerExtension

noncomputable section

variable {k : Type u} [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] {j : ℕ} (R : FunctorialBlowupTower k j)
  (J : LocalCenterChoice R)

include p

lemma exists_blowup_pullback_square (h3 : Ingredients.GlobalCenterSmoothCompatible.{u}) (hC : J.IsCanonical) (hOK : J.IsAdmissible) {V W : Desingularization.Functorial.Variety k} (a : SmoothMorphism W V) :
    ∃ g : blowupScheme R J W ⟶ blowupScheme R J V, IsPullback g (blowupProj R J W) (blowupProj R J V) (R.map a j) := by
  have : Smooth (R.map a j) := SmoothBaseChangeOfTower.map_smooth R a
  have hW := isBlowup_blowupProj R J W
  rw [h3 k p j R J hC hOK V W a] at hW
  have hP := isBlowup_pullback_of_flat _ _ _ (blowupProj R J V) (globalCenter R J V) (R.map a j)
    (isBlowup_blowupProj R J V)
  obtain ⟨u, hu, -⟩ := hP.2 _ (blowupProj R J W) hW.1
  obtain ⟨v, hv, -⟩ := hW.2 _ (pullback.snd (blowupProj R J V) (R.map a j)) hP.1
  obtain ⟨w₀, -, hW1⟩ := hW.2 _ (blowupProj R J W) hW.1
  obtain ⟨w₁, -, hP1⟩ := hP.2 _ (pullback.snd (blowupProj R J V) (R.map a j)) hP.1
  let e : blowupScheme R J W ≅ pullback (blowupProj R J V) (R.map a j) :=
    { hom := u, inv := v
      hom_inv_id := (hW1 _ (by simp [hv, hu])).trans (hW1 _ (by simp)).symm
      inv_hom_id := (hP1 _ (by simp [hu, hv])).trans (hP1 _ (by simp)).symm }
  refine ⟨u ≫ pullback.fst _ _, IsPullback.of_iso_pullback ⟨?_⟩ e rfl hu⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, hu]

def blowupMap (h3 : Ingredients.GlobalCenterSmoothCompatible.{u}) (hC : J.IsCanonical) (hOK : J.IsAdmissible) {V W : Desingularization.Functorial.Variety k} (a : SmoothMorphism W V) :
    blowupScheme R J W ⟶ blowupScheme R J V :=
  Classical.choose (exists_blowup_pullback_square p R J h3 hC hOK a)

lemma blowupMap_isPullback (h3 : Ingredients.GlobalCenterSmoothCompatible.{u}) (hC : J.IsCanonical) (hOK : J.IsAdmissible) {V W : Desingularization.Functorial.Variety k} (a : SmoothMorphism W V) :
    IsPullback (blowupMap p R J h3 hC hOK a) (blowupProj R J W) (blowupProj R J V) (R.map a j) := by
  exact Classical.choose_spec (exists_blowup_pullback_square p R J h3 hC hOK a)

def extendedTowerMap (h3 : Ingredients.GlobalCenterSmoothCompatible.{u}) (hC : J.IsCanonical) (hOK : J.IsAdmissible) {V W : Desingularization.Functorial.Variety k} (a : SmoothMorphism W V) (i : ℕ) :
    (extendedTower R J W).stage i ⟶ (extendedTower R J V).stage i :=
  TowerAppend.appendMap (j := j) (R.map a) (blowupMap p R J h3 hC hOK a) i

lemma tower_map_isPullback_unique {V W : Desingularization.Functorial.Variety k} (a : SmoothMorphism W V) (i : ℕ) :
    IsPullback (R.map a i) ((R.T W).toBase i) ((R.T V).toBase i) a.f ∧
      (∀ h : (R.T W).stage i ⟶ (R.T V).stage i, h ≫ (R.T V).toBase i = (R.T W).toBase i ≫ a.f → h = R.map a i) ∧
      (R.T W).blowupMap i ≫ R.map a i = R.map a (i + 1) ≫ (R.T V).blowupMap i ∧
      (R.T W).center i = ((R.T V).center i).comap (R.map a i) := by
  exact Classical.choose_spec (R.func V W a) i

lemma extendedTower_hom_ext (hBR : Ingredients.BlowupOfReducedIsReducedAndDense.{u}) (hOK : J.IsAdmissible)
    {V W : Desingularization.Functorial.Variety k} (a : SmoothMorphism W V) (i i' : ℕ)
    {h₁ h₂ : (extendedTower R J W).stage i' ⟶ (extendedTower R J V).stage i}
    (e₁ : h₁ ≫ (extendedTower R J V).toBase i = (extendedTower R J W).toBase i' ≫ a.f)
    (e₂ : h₂ ≫ (extendedTower R J V).toBase i = (extendedTower R J W).toBase i' ≫ a.f) : h₁ = h₂ := by
  obtain ⟨RV, hRV, hV⟩ := isAdmissible_extendedTower R J hBR hOK V
  obtain ⟨RW, hRW, hW⟩ := isAdmissible_extendedTower R J hBR hOK W
  obtain ⟨-, -, -, hpV, -, -, hisoV⟩ := hV i
  obtain ⟨-, -, -, -, hredW, hdW, -⟩ := hW i'
  have := hisoV
  have := hredW
  have := a.smooth
  have := V.reduced
  have := W.reduced
  have := V.locally_of_finite_type
  have := W.locally_of_finite_type
  refine TowerAppend.hom_ext_of_dense ((extendedTower R J V).toBase i) RV
    ((extendedTower R J W).toBase i') a.f _ hdW ?_ e₁ e₂
  intro y hy
  exact (hRV _).2 ((regular_iff_regular_under_smooth k W.scheme V.scheme W.structureMap V.structureMap
    a.f a.overK _).1 ((hRW _).1 hy))

lemma isTowerPullback_extendedTower (h3 : Ingredients.GlobalCenterSmoothCompatible.{u}) (hBR : Ingredients.BlowupOfReducedIsReducedAndDense.{u}) (hC : J.IsCanonical) (hOK : J.IsAdmissible) (V W : Desingularization.Functorial.Variety k)
    (a : SmoothMorphism W V) : IsTowerPullback (extendedTower R J V) (extendedTower R J W) a.f := by
  have hsq : ∀ i, IsPullback (extendedTowerMap p R J h3 hC hOK a i) ((extendedTower R J W).toBase i)
      ((extendedTower R J V).toBase i) a.f := by
    intro i
    unfold extendedTowerMap
    by_cases hi : i ≤ j
    · rw [TowerAppend.appendMap_of_le _ _ hi, extendedTower_structureMap_of_le W hi,
        extendedTower_structureMap_of_le V hi]
      exact TowerAppend.isPullback_conj_iso (tower_map_isPullback_unique p R a i).1 _ _
    · rw [TowerAppend.appendMap_of_not_le _ _ hi, extendedTower_structureMap_of_not_le W hi,
        extendedTower_structureMap_of_not_le V hi]
      exact TowerAppend.isPullback_conj_iso
        ((blowupMap_isPullback p R J h3 hC hOK a).paste_vert (tower_map_isPullback_unique p R a j).1) _ _
  refine ⟨extendedTowerMap p R J h3 hC hOK a, fun i => ⟨hsq i, fun h hh =>
    extendedTower_hom_ext p R J hBR hOK a i i hh (hsq i).w, ?_, ?_⟩⟩
  · refine extendedTower_hom_ext p R J hBR hOK a i (i + 1) ?_ ?_
    · rw [Category.assoc, (hsq i).w, ← Category.assoc, BlowupTower.blowupMap_comp_toBase]
    · rw [Category.assoc, BlowupTower.blowupMap_comp_toBase, (hsq (i + 1)).w]
  · rcases lt_trichotomy i j with hlt | hij | hgt
    · rw [extendedTower_center_of_lt W hlt, extendedTower_center_of_lt V hlt,
        (tower_map_isPullback_unique p R a i).2.2.2]
      unfold extendedTowerMap
      rw [TowerAppend.appendMap_of_le _ _ hlt.le]
      simp only [← Scheme.IdealSheafData.comap_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · subst hij
      rw [extendedTower_center_self W, extendedTower_center_self V, h3 k p _ R J hC hOK V W a]
      unfold extendedTowerMap
      rw [TowerAppend.appendMap_of_le _ _ le_rfl]
      simp only [← Scheme.IdealSheafData.comap_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · rw [extendedTower_center_of_gt W hgt, extendedTower_center_of_gt V hgt,
        Scheme.IdealSheafData.comap_top]

theorem exists_extension_prefix (h3 : Ingredients.GlobalCenterSmoothCompatible.{u}) (hBR : Ingredients.BlowupOfReducedIsReducedAndDense.{u}) (hC : J.IsCanonical) (hOK : J.IsAdmissible) :
    ∃ R' : FunctorialBlowupTower k (j + 1), IsTowerExtension R R' (globalCenter R J) := by
  refine ⟨⟨extendedTower R J, isAdmissible_extendedTower R J hBR hOK,
    fun V W a => isTowerPullback_extendedTower p R J h3 hBR hC hOK V W a,
    fun V _ => nonRegularLocus_subset_extendedTower_image p R J hC hOK V⟩, fun V => ?_⟩
  refine ⟨fun i hi => TowerAppend.appendIsoOfLe (B := blowupScheme R J V) hi,
    fun i hi => (extendedTower_structureMap_of_le V hi).symm, fun i hi => ?_,
    fun i hi => extendedTower_center_of_lt V hi, extendedTower_center_self V⟩
  show (extendedTower R J V).blowupMap i ≫ _ = _
  rw [extendedTower_proj_of_lt V hi]
  simp

end

end Desingularization.FunctorialResolution.TowerExtension

namespace Desingularization.FunctorialResolution

theorem tower_extension_of (h3 : Ingredients.GlobalCenterSmoothCompatible.{u}) (hBR : Ingredients.BlowupOfReducedIsReducedAndDense.{u}) : Ingredients.ExistsTowerExtension.{u} := by
  intro k _ _ p _ _ j R J hC hOK
  exact TowerExtension.exists_extension_prefix p R J h3 hBR hC hOK

end Desingularization.FunctorialResolution
