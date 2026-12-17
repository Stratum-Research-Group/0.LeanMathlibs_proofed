import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerExtension.ColorsAndConditions
import Desingularization.FunctorialResolution.TowerAppend.DenseExtensionality
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.AppendedStages
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

noncomputable section

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isBlowupAlong_iso_top {X A : Scheme.{u}} (e : A ≅ X) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong e.hom (⊤ : X.IdealSheafData) :=
  _root_.Desingularization.FunctorialResolution.TowerAppend.isBlowup_iso_top e

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isBlowupAlong_conj {X X' A A' : Scheme.{u}} {π : A ⟶ X} {I : X.IdealSheafData}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π I) (e1 : A' ≅ A) (e0 : X' ≅ X) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (e1.hom ≫ π ≫ e0.inv) (I.comap e0.hom) :=
  _root_.Desingularization.FunctorialResolution.TowerAppend.isBlowup_conj_iso h e1 e0

section
variable {X : Scheme.{u}} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredTower X) (j : ℕ) (B : Scheme.{u})

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendStage (i : ℕ) : Scheme.{u} := if i ≤ j then T.Y i else B

variable {T j B}

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoBelow {i : ℕ} (h : i ≤ j) : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendStage T j B i ≅ T.Y i := eqToIso (if_pos h)

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoAbove {i : ℕ} (h : ¬ i ≤ j) : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendStage T j B i ≅ B := eqToIso (if_neg h)

variable (πB : B ⟶ T.Y j) (c : (T.Y j).IdealSheafData) (Bn : ℕ → Set B)

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendStructureMap (i : ℕ) : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendStage T j B i ⟶ X :=
  if h : i ≤ j then (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoBelow h).hom ≫ T.p i else (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoAbove h).hom ≫ πB ≫ T.p j

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendProj (i : ℕ) : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendStage T j B (i + 1) ⟶ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendStage T j B i :=
  if h : i + 1 ≤ j then (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoBelow h).hom ≫ T.π i ≫ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoBelow (Nat.le_of_succ_le h)).inv
  else if h' : i = j then (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoAbove h).hom ≫ πB ≫ eqToHom (congrArg T.Y h'.symm) ≫ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoBelow h'.le).inv
  else (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoAbove h).hom ≫ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoAbove (by omega)).inv

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendCenter (i : ℕ) : (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendStage T j B i).IdealSheafData :=
  if h : i < j then (T.c i).comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoBelow h.le).hom
  else if h' : i = j then c.comap ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoBelow h'.le).hom ≫ eqToHom (congrArg T.Y h'))
  else ⊤

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendColors (i : ℕ) (n : ℕ) : Set (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendStage T j B i) :=
  if h : i ≤ j then (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoBelow h).hom ⁻¹' T.B i n else (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoAbove h).hom ⁻¹' Bn n

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendStructureMap_of_le {i : ℕ} (h : i ≤ j) : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendStructureMap πB i = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoBelow h).hom ≫ T.p i := dif_pos h
lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendStructureMap_of_not_le {i : ℕ} (h : ¬ i ≤ j) : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendStructureMap πB i = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoAbove h).hom ≫ πB ≫ T.p j := dif_neg h
lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendProj_of_lt {i : ℕ} (h : i < j) : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendProj πB i = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoBelow h).hom ≫ T.π i ≫ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoBelow h.le).inv := dif_pos h
lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendProj_self : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendProj πB j = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoAbove (by omega : ¬ j + 1 ≤ j)).hom ≫ πB ≫ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoBelow le_rfl).inv := by
  unfold _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendProj; rw [dif_neg (by omega), dif_pos rfl]; simp
lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendProj_of_gt {i : ℕ} (h : j < i) : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendProj πB i = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoAbove (by omega : ¬ i + 1 ≤ j)).hom ≫ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoAbove (by omega)).inv := by
  unfold _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendProj; rw [dif_neg (by omega), dif_neg (by omega)]
lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendCenter_of_lt {i : ℕ} (h : i < j) : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendCenter (B := B) c i = (T.c i).comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoBelow h.le).hom := dif_pos h
lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendCenter_self : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendCenter (B := B) c j = c.comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoBelow le_rfl).hom := by
  simp [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendCenter]
lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendCenter_of_gt {i : ℕ} (h : j < i) : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendCenter (B := B) c i = (⊤ : B.IdealSheafData).comap (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoAbove (by omega)).hom := by
  unfold _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendCenter; rw [dif_neg (by omega), dif_neg (by omega), Scheme.IdealSheafData.comap_top]
lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendColors_of_le {i : ℕ} (h : i ≤ j) (n : ℕ) : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendColors (T := T) Bn i n = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoBelow h).hom ⁻¹' T.B i n := by
  unfold _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendColors; rw [dif_pos h]
lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendColors_of_not_le {i : ℕ} (h : ¬ i ≤ j) (n : ℕ) : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendColors (T := T) Bn i n = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoAbove h).hom ⁻¹' Bn n := by
  unfold _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendColors; rw [dif_neg h]

@[reducible] def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendTower (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong πB c) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredTower X where
  Y := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendStage T j B
  p := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendStructureMap πB
  π := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendProj πB
  c := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendCenter c
  B := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendColors Bn
  p_zero := by
    rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendStructureMap_of_le _ (Nat.zero_le j)]; have := T.p_zero; infer_instance
  π_p i := by
    rcases lt_trichotomy i j with h | rfl | h
    · rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendProj_of_lt _ h, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendStructureMap_of_le _ h.le, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendStructureMap_of_le _ h]; simp [T.π_p]
    · rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendProj_self, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendStructureMap_of_le _ le_rfl, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendStructureMap_of_not_le _ (by omega)]; simp
    · rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendProj_of_gt _ h, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendStructureMap_of_not_le _ (by omega), _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendStructureMap_of_not_le _ (by omega)]; simp
  blowup i := by
    rcases lt_trichotomy i j with h | rfl | h
    · rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendProj_of_lt _ h, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendCenter_of_lt _ h]; exact _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isBlowupAlong_conj (T.blowup i) _ _
    · rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendProj_self, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendCenter_self]; exact _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isBlowupAlong_conj hB _ _
    · rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendProj_of_gt _ h, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendCenter_of_gt _ h, Scheme.IdealSheafData.comap_top]
      exact _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isBlowupAlong_iso_top ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoAbove (by omega : ¬ i + 1 ≤ j)).trans (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoAbove (by omega : ¬ i ≤ j)).symm)

end

section
variable {X X' : Scheme.{u}} {T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredTower X} {T' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredTower X'} {j : ℕ} {B B' : Scheme.{u}}

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendMap (g : ∀ i, T'.Y i ⟶ T.Y i) (gB : B' ⟶ B) (i : ℕ) : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendStage T' j B' i ⟶ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendStage T j B i :=
  if h : i ≤ j then (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoBelow h).hom ≫ g i ≫ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoBelow h).inv else (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoAbove h).hom ≫ gB ≫ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoAbove h).inv

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendMap_of_le (g : ∀ i, T'.Y i ⟶ T.Y i) (gB : B' ⟶ B) {i : ℕ} (h : i ≤ j) :
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendMap (j := j) g gB i = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoBelow h).hom ≫ g i ≫ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoBelow h).inv := dif_pos h
lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendMap_of_not_le (g : ∀ i, T'.Y i ⟶ T.Y i) (gB : B' ⟶ B) {i : ℕ} (h : ¬ i ≤ j) :
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.appendMap (j := j) g gB i = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoAbove h).hom ≫ gB ≫ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isoAbove h).inv := dif_neg h

end

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.preimage_closure_iso {A A' : Scheme.{u}} (e : A ≅ A') (S : Set A') :
    e.hom ⁻¹' closure S = closure (e.hom ⁻¹' S) := by
  exact e.hom.homeomorph.preimage_closure S

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.iso_hom_inv_apply {A A' : Scheme.{u}} (e : A ≅ A') (x : A') : e.hom (e.inv x) = x := by
  rw [← Scheme.Hom.comp_apply, e.inv_hom_id]; rfl

end

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.AppendedStages
