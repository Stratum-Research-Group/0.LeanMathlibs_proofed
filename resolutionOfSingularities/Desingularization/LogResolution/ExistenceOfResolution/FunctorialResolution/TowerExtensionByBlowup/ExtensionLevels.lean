import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.BlowupIsomorphisms
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.ExtensionLevels
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

noncomputable section

section
variable {X : Scheme.{u}} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerOfBlowups X) (j : ℕ) (B : Scheme.{u})

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevel (i : ℕ) : Scheme.{u} := if i ≤ j then T.Y i else B

variable {T j B}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfLe {i : ℕ} (h : i ≤ j) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevel T j B i ≅ T.Y i := eqToIso (if_pos h)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfNotLe {i : ℕ} (h : ¬ i ≤ j) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevel T j B i ≅ B := eqToIso (if_neg h)

variable (πB : B ⟶ T.Y j) (c : (T.Y j).IdealSheafData)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionStructureMap (i : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevel T j B i ⟶ X :=
  if h : i ≤ j then (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfLe h).hom ≫ T.p i else (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfNotLe h).hom ≫ πB ≫ T.p j

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionProj (i : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevel T j B (i + 1) ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevel T j B i :=
  if h : i + 1 ≤ j then (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfLe h).hom ≫ T.π i ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfLe (Nat.le_of_succ_le h)).inv
  else if h' : i = j then (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfNotLe h).hom ≫ πB ≫ eqToHom (congrArg T.Y h'.symm) ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfLe h'.le).inv
  else (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfNotLe h).hom ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfNotLe (by omega)).inv

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionCenter (i : ℕ) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevel T j B i).IdealSheafData :=
  if h : i < j then (T.c i).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfLe h.le).hom
  else if h' : i = j then c.comap ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfLe h'.le).hom ≫ eqToHom (congrArg T.Y h'))
  else ⊤

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionStructureMap_of_le {i : ℕ} (h : i ≤ j) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionStructureMap πB i = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfLe h).hom ≫ T.p i := dif_pos h
lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionStructureMap_of_not_le {i : ℕ} (h : ¬ i ≤ j) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionStructureMap πB i = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfNotLe h).hom ≫ πB ≫ T.p j := dif_neg h
lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionProj_below {i : ℕ} (h : i < j) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionProj πB i = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfLe h).hom ≫ T.π i ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfLe h.le).inv := dif_pos h
lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionProj_self : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionProj πB j = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfNotLe (by omega : ¬ j + 1 ≤ j)).hom ≫ πB ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfLe le_rfl).inv := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionProj; rw [dif_neg (by omega), dif_pos rfl]; simp
lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionProj_above {i : ℕ} (h : j < i) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionProj πB i = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfNotLe (by omega : ¬ i + 1 ≤ j)).hom ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfNotLe (by omega)).inv := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionProj; rw [dif_neg (by omega), dif_neg (by omega)]
lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionCenter_below {i : ℕ} (h : i < j) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionCenter (B := B) c i = (T.c i).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfLe h.le).hom := dif_pos h
lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionCenter_self : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionCenter (B := B) c j = c.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfLe le_rfl).hom := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionCenter]
lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionCenter_above {i : ℕ} (h : j < i) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionCenter (B := B) c i = (⊤ : B.IdealSheafData).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfNotLe (by omega)).hom := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionCenter; rw [dif_neg (by omega), dif_neg (by omega), Scheme.IdealSheafData.comap_top]

@[reducible] def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionTower (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong πB c) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerOfBlowups X where
  Y := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevel T j B
  p := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionStructureMap πB
  π := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionProj πB
  c := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionCenter c
  p_zero := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionStructureMap_of_le _ (Nat.zero_le j)]; have := T.p_zero; infer_instance
  π_p i := by
    rcases lt_trichotomy i j with h | rfl | h
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionProj_below _ h, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionStructureMap_of_le _ h.le, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionStructureMap_of_le _ h]; simp [T.π_p]
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionProj_self, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionStructureMap_of_le _ le_rfl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionStructureMap_of_not_le _ (by omega)]; simp
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionProj_above _ h, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionStructureMap_of_not_le _ (by omega), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionStructureMap_of_not_le _ (by omega)]; simp
  blowup i := by
    rcases lt_trichotomy i j with h | rfl | h
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionProj_below _ h, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionCenter_below _ h]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isBlowupAlong_iso_conj (T.blowup i) _ _
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionProj_self, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionCenter_self]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isBlowupAlong_iso_conj hB _ _
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionProj_above _ h, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionCenter_above _ h, Scheme.IdealSheafData.comap_top]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isBlowupAlong_iso_of_top ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfNotLe (by omega : ¬ i + 1 ≤ j)).trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfNotLe (by omega : ¬ i ≤ j)).symm)

end

section
variable {X X' : Scheme.{u}} {T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerOfBlowups X} {T' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerOfBlowups X'} {j : ℕ} {B B' : Scheme.{u}}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionMap (g : ∀ i, T'.Y i ⟶ T.Y i) (gB : B' ⟶ B) (i : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevel T' j B' i ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevel T j B i :=
  if h : i ≤ j then (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfLe h).hom ≫ g i ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfLe h).inv else (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfNotLe h).hom ≫ gB ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfNotLe h).inv

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionMap_of_le (g : ∀ i, T'.Y i ⟶ T.Y i) (gB : B' ⟶ B) {i : ℕ} (h : i ≤ j) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionMap (j := j) g gB i = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfLe h).hom ≫ g i ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfLe h).inv := dif_pos h
lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionMap_of_not_le (g : ∀ i, T'.Y i ⟶ T.Y i) (gB : B' ⟶ B) {i : ℕ} (h : ¬ i ≤ j) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionMap (j := j) g gB i = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfNotLe h).hom ≫ gB ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.extensionLevelIsoOfNotLe h).inv := dif_neg h

end

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.isPullback_iso_conj {A A' C C' W V : Scheme.{u}} {g : A ⟶ C} {pW : A ⟶ W} {pV : C ⟶ V} {f : W ⟶ V}
    (h : IsPullback g pW pV f) (eW : A' ≅ A) (eV : C' ≅ C) :
    IsPullback (eW.hom ≫ g ≫ eV.inv) (eW.hom ≫ pW) (eV.hom ≫ pV) f :=
  IsPullback.of_iso h eW.symm eV.symm (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.resolution_conditions_of_iso {A A' X : Scheme.{u}} (e : A ≅ A') (q : A' ⟶ X) (Rg : X.Opens) (N : Set X)
    (I : A'.IdealSheafData) (hs : (I.support : Set A') ⊆ q ⁻¹' N) (hnd : IsNowhereDense (I.support : Set A'))
    (hpr : IsProper q) (hred : IsReduced A') (hd : Dense ((q ⁻¹ᵁ Rg : A'.Opens) : Set A'))
    (hiso : IsIso (q ∣_ Rg)) :
    ((I.comap e.hom).support : Set A) ⊆ (e.hom ≫ q) ⁻¹' N ∧ IsNowhereDense ((I.comap e.hom).support : Set A) ∧
      IsProper (e.hom ≫ q) ∧ IsReduced A ∧ Dense (((e.hom ≫ q) ⁻¹ᵁ Rg : A.Opens) : Set A) ∧
      IsIso ((e.hom ≫ q) ∣_ Rg) := by
  have hset : ((I.comap e.hom).support : Set A) = e.hom.homeomorph ⁻¹' (I.support : Set A') := by
    ext y
    rw [Set.mem_preimage, Scheme.Hom.homeomorph_apply, Scheme.IdealSheafData.support_comap,
      TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [hset, Set.mem_preimage, Scheme.Hom.homeomorph_apply] at hy
    rw [Set.mem_preimage, Scheme.Hom.comp_apply]
    exact hs hy
  · rw [hset]
    unfold IsNowhereDense at hnd ⊢
    rw [← Homeomorph.preimage_closure, ← Homeomorph.preimage_interior, hnd, Set.preimage_empty]
  · have := hpr; infer_instance
  · have := hred; exact isReduced_of_isOpenImmersion e.hom
  · exact hd.preimage e.hom.isOpenEmbedding.isOpenMap
  · rw [morphismRestrict_comp]
    have : IsIso (e.hom ∣_ q ⁻¹ᵁ Rg) := by infer_instance
    exact IsIso.comp_isIso' this hiso

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerExtensionByBlowup.ExtensionLevels
