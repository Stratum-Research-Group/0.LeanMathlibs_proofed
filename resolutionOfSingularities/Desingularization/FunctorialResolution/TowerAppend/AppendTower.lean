import Desingularization.FunctorialResolution.TowerAppend.DenseExtensionality
import Desingularization.FunctorialResolution.FunctorialBlowupTower.Defs
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.SingleBlowup.BlowupResolutions Desingularization.Functorial

universe u

namespace Desingularization.FunctorialResolution.TowerAppend

noncomputable section

section
variable {X : Scheme.{u}} (T : Desingularization.Functorial.BlowupTower X) (j : ℕ) (B : Scheme.{u})

def appendScheme (i : ℕ) : Scheme.{u} := if i ≤ j then T.stage i else B

variable {T j B}

def appendIsoOfLe {i : ℕ} (h : i ≤ j) : appendScheme T j B i ≅ T.stage i := eqToIso (if_pos h)

def appendIsoOfNotLe {i : ℕ} (h : ¬ i ≤ j) : appendScheme T j B i ≅ B := eqToIso (if_neg h)

variable (πB : B ⟶ T.stage j) (c : (T.stage j).IdealSheafData)

def appendStructureMap (i : ℕ) : appendScheme T j B i ⟶ X :=
  if h : i ≤ j then (appendIsoOfLe h).hom ≫ T.toBase i else (appendIsoOfNotLe h).hom ≫ πB ≫ T.toBase j

def appendProj (i : ℕ) : appendScheme T j B (i + 1) ⟶ appendScheme T j B i :=
  if h : i + 1 ≤ j then (appendIsoOfLe h).hom ≫ T.blowupMap i ≫ (appendIsoOfLe (Nat.le_of_succ_le h)).inv
  else if h' : i = j then (appendIsoOfNotLe h).hom ≫ πB ≫ eqToHom (congrArg T.stage h'.symm) ≫ (appendIsoOfLe h'.le).inv
  else (appendIsoOfNotLe h).hom ≫ (appendIsoOfNotLe (by omega)).inv

def appendCenter (i : ℕ) : (appendScheme T j B i).IdealSheafData :=
  if h : i < j then (T.center i).comap (appendIsoOfLe h.le).hom
  else if h' : i = j then c.comap ((appendIsoOfLe h'.le).hom ≫ eqToHom (congrArg T.stage h'))
  else ⊤

lemma appendStructureMap_of_le {i : ℕ} (h : i ≤ j) : appendStructureMap πB i = (appendIsoOfLe h).hom ≫ T.toBase i := by
  unfold appendStructureMap
  rw [dif_pos h]

lemma appendStructureMap_of_not_le {i : ℕ} (h : ¬ i ≤ j) : appendStructureMap πB i = (appendIsoOfNotLe h).hom ≫ πB ≫ T.toBase j := by
  unfold appendStructureMap
  rw [dif_neg h]

lemma appendProj_of_lt {i : ℕ} (h : i < j) : appendProj πB i = (appendIsoOfLe h).hom ≫ T.blowupMap i ≫ (appendIsoOfLe h.le).inv := by
  unfold appendProj
  rw [dif_pos (show i + 1 ≤ j from h)]

lemma appendProj_self : appendProj πB j = (appendIsoOfNotLe (by omega : ¬ j + 1 ≤ j)).hom ≫ πB ≫ (appendIsoOfLe le_rfl).inv := by
  unfold appendProj
  rw [dif_neg (by omega), dif_pos rfl]
  simp only [eqToHom_refl, Category.id_comp]

lemma appendProj_of_gt {i : ℕ} (h : j < i) :
    appendProj πB i = (appendIsoOfNotLe (by omega : ¬ i + 1 ≤ j)).hom ≫ (appendIsoOfNotLe (by omega)).inv := by
  unfold appendProj
  rw [dif_neg (by omega : ¬ i + 1 ≤ j), dif_neg (by omega : ¬ i = j)]

lemma appendCenter_of_lt {i : ℕ} (h : i < j) : appendCenter (B := B) c i = (T.center i).comap (appendIsoOfLe h.le).hom := by
  unfold appendCenter
  rw [dif_pos h]

lemma appendCenter_self : appendCenter (B := B) c j = c.comap (appendIsoOfLe le_rfl).hom := by
  unfold appendCenter
  rw [dif_neg (lt_irrefl j), dif_pos rfl]
  simp only [eqToHom_refl, Category.comp_id]

lemma appendCenter_of_gt {i : ℕ} (h : j < i) :
    appendCenter (B := B) c i = (⊤ : B.IdealSheafData).comap (appendIsoOfNotLe (by omega)).hom := by
  unfold appendCenter
  rw [dif_neg (by omega : ¬ i < j), dif_neg (by omega : ¬ i = j), Scheme.IdealSheafData.comap_top]

@[reducible] def appendTower (hB : Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong πB c) : Desingularization.Functorial.BlowupTower X where
  stage := appendScheme T j B
  toBase := appendStructureMap πB
  blowupMap := appendProj πB
  center := appendCenter c
  isIso_toBase_zero := by
    rw [appendStructureMap_of_le _ (Nat.zero_le j)]; have := T.isIso_toBase_zero; infer_instance
  blowupMap_comp_toBase i := by
    rcases lt_trichotomy i j with h | rfl | h
    · rw [appendProj_of_lt _ h, appendStructureMap_of_le _ h.le, appendStructureMap_of_le _ h]; simp [T.blowupMap_comp_toBase]
    · rw [appendProj_self, appendStructureMap_of_le _ le_rfl, appendStructureMap_of_not_le _ (by omega)]; simp
    · rw [appendProj_of_gt _ h, appendStructureMap_of_not_le _ (by omega), appendStructureMap_of_not_le _ (by omega)]; simp
  isBlowup i := by
    rcases lt_trichotomy i j with h | rfl | h
    · rw [appendProj_of_lt _ h, appendCenter_of_lt _ h]; exact isBlowup_conj_iso (T.isBlowup i) _ _
    · rw [appendProj_self, appendCenter_self]; exact isBlowup_conj_iso hB _ _
    · rw [appendProj_of_gt _ h, appendCenter_of_gt _ h, Scheme.IdealSheafData.comap_top]
      exact isBlowup_iso_top ((appendIsoOfNotLe (by omega : ¬ i + 1 ≤ j)).trans (appendIsoOfNotLe (by omega : ¬ i ≤ j)).symm)

end

section
variable {X X' : Scheme.{u}} {T : Desingularization.Functorial.BlowupTower X} {T' : Desingularization.Functorial.BlowupTower X'} {j : ℕ} {B B' : Scheme.{u}}

def appendMap (g : ∀ i, T'.stage i ⟶ T.stage i) (gB : B' ⟶ B) (i : ℕ) : appendScheme T' j B' i ⟶ appendScheme T j B i :=
  if h : i ≤ j then (appendIsoOfLe h).hom ≫ g i ≫ (appendIsoOfLe h).inv else (appendIsoOfNotLe h).hom ≫ gB ≫ (appendIsoOfNotLe h).inv

lemma appendMap_of_le (g : ∀ i, T'.stage i ⟶ T.stage i) (gB : B' ⟶ B) {i : ℕ} (h : i ≤ j) :
    appendMap (j := j) g gB i = (appendIsoOfLe h).hom ≫ g i ≫ (appendIsoOfLe h).inv := by
  unfold appendMap
  rw [dif_pos h]

lemma appendMap_of_not_le (g : ∀ i, T'.stage i ⟶ T.stage i) (gB : B' ⟶ B) {i : ℕ} (h : ¬ i ≤ j) :
    appendMap (j := j) g gB i = (appendIsoOfNotLe h).hom ≫ gB ≫ (appendIsoOfNotLe h).inv := by
  unfold appendMap
  rw [dif_neg h]

end

lemma isPullback_conj_iso {A A' C C' W V : Scheme.{u}} {g : A ⟶ C} {pW : A ⟶ W} {pV : C ⟶ V} {f : W ⟶ V}
    (h : IsPullback g pW pV f) (eW : A' ≅ A) (eV : C' ≅ C) :
    IsPullback (eW.hom ≫ g ≫ eV.inv) (eW.hom ≫ pW) (eV.hom ≫ pV) f := by
  exact h.of_iso' eW eV (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)

lemma admissible_transport_iso {A A' X : Scheme.{u}} (e : A ≅ A') (q : A' ⟶ X) (Rg : X.Opens) (N : Set X)
    (I : A'.IdealSheafData) (hs : (I.support : Set A') ⊆ q ⁻¹' N) (hnd : IsNowhereDense (I.support : Set A'))
    (hpr : IsProper q) (hred : IsReduced A') (hd : Dense ((q ⁻¹ᵁ Rg : A'.Opens) : Set A'))
    (hiso : IsIso (q ∣_ Rg)) :
    ((I.comap e.hom).support : Set A) ⊆ (e.hom ≫ q) ⁻¹' N ∧ IsNowhereDense ((I.comap e.hom).support : Set A) ∧
      IsProper (e.hom ≫ q) ∧ IsReduced A ∧ Dense (((e.hom ≫ q) ⁻¹ᵁ Rg : A.Opens) : Set A) ∧
      IsIso ((e.hom ≫ q) ∣_ Rg) := by
  haveI := hpr
  haveI := hred
  haveI := hiso
  have hpre : ∀ S : Set A', (e.hom ⁻¹' S : Set A) = (Scheme.homeoOfIso e).symm '' S := by
    intro S
    rw [Homeomorph.image_symm, Scheme.coe_homeoOfIso]
  refine ⟨?_, ?_, inferInstance, isReduced_of_isOpenImmersion e.hom, ?_, ?_⟩
  · intro x hx
    rw [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage] at hx
    simpa using hs hx
  · rw [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage, hpre]
    exact (Scheme.homeoOfIso e).symm.isInducing.isNowhereDense_image hnd
  · have h1 : (((e.hom ≫ q) ⁻¹ᵁ Rg : A.Opens) : Set A) = e.hom ⁻¹' ((q ⁻¹ᵁ Rg : A'.Opens) : Set A') := by
      ext x
      simp
    rw [h1, hpre]
    exact ((Scheme.homeoOfIso e).symm.surjective.denseRange).dense_image
      (Scheme.homeoOfIso e).symm.continuous hd
  · rw [morphismRestrict_comp]
    have he : IsIso (e.hom ∣_ q ⁻¹ᵁ Rg) := by
      unfold morphismRestrict
      infer_instance
    exact IsIso.comp_isIso' he hiso

end

end Desingularization.FunctorialResolution.TowerAppend
