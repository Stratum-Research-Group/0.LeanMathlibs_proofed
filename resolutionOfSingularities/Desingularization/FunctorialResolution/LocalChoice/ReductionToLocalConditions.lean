import Desingularization.FunctorialResolution.FunctorialBlowupTower.SmoothMorphismsAndTowerMaps
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.SingleBlowup.BlowupResolutions Desingularization.Functorial

universe u

namespace Desingularization.FunctorialResolution

namespace LocalChoice

variable {k : Type u} [Field k] {j : ℕ} (R : FunctorialBlowupTower k j)

def CommonRoofExists : Prop :=
  ∀ (X₁ X₂ X₃ : Desingularization.Functorial.Variety k) (a : SmoothMorphism X₁ X₂) (b : SmoothMorphism X₃ X₂) (ξ₁ : X₁.scheme) (ξ₃ : X₃.scheme),
    R.IsGenericSingularPoint X₁ ξ₁ → R.IsGenericSingularPoint X₃ ξ₃ → a.f ξ₁ = b.f ξ₃ →
    ∃ (Y : Desingularization.Functorial.Variety k) (c : SmoothMorphism Y X₁) (d : SmoothMorphism Y X₃) (y : Y.scheme),
      R.IsGenericSingularPoint Y y ∧ c.f y = ξ₁ ∧ d.f y = ξ₃ ∧ c.f ≫ a.f = d.f ≫ b.f

def GenericOfAdmissible : Prop :=
  ∀ (V W : Desingularization.Functorial.Variety k) (a : SmoothMorphism W V) (w : W.scheme) (ξ : V.scheme), a.f w = ξ → R.IsGenericSingularPoint V ξ →
    ∀ J : (R.localScheme W w).IdealSheafData, R.IsResolvingLocalCenter W w J → R.IsGenericSingularPoint W w

def TowerIdealDescent : Prop :=
  ∀ (X Y : Desingularization.Functorial.Variety k) (b : SmoothMorphism Y X) (y : Y.scheme) (ξ : X.scheme) (hb : b.f y = ξ), R.IsGenericSingularPoint Y y → R.IsGenericSingularPoint X ξ →
    ∀ I : (R.localScheme Y y).IdealSheafData, R.IsResolvingLocalCenter Y y I →
    (∀ (Z : Desingularization.Functorial.Variety k) (z : Z.scheme), R.IsGenericSingularPoint Z z → ∀ (c d : SmoothMorphism Z Y) (hc : c.f z = y) (hd : d.f z = y),
      c.f ≫ b.f = d.f ≫ b.f → I.comap (R.localSchemeMapOfEq c z y hc) = I.comap (R.localSchemeMapOfEq d z y hd)) →
    (I.map (R.localSchemeMapOfEq b y ξ hb)).comap (R.localSchemeMapOfEq b y ξ hb) = I

def MapComapIdentity : Prop :=
  ∀ (X Y : Desingularization.Functorial.Variety k) (b : SmoothMorphism Y X) (y : Y.scheme) (ξ : X.scheme) (hb : b.f y = ξ), R.IsGenericSingularPoint Y y → R.IsGenericSingularPoint X ξ →
    ∀ J : (R.localScheme X ξ).IdealSheafData, (J.comap (R.localSchemeMapOfEq b y ξ hb)).map (R.localSchemeMapOfEq b y ξ hb) = J

def AdmissibleAscends : Prop :=
  ∀ (X Y : Desingularization.Functorial.Variety k) (b : SmoothMorphism Y X) (y : Y.scheme) (ξ : X.scheme) (hb : b.f y = ξ), R.IsGenericSingularPoint Y y → R.IsGenericSingularPoint X ξ →
    ∀ J : (R.localScheme X ξ).IdealSheafData, R.IsResolvingLocalCenter X ξ J → R.IsResolvingLocalCenter Y y (J.comap (R.localSchemeMapOfEq b y ξ hb))

def AdmissibleDescends : Prop :=
  ∀ (X Y : Desingularization.Functorial.Variety k) (b : SmoothMorphism Y X) (y : Y.scheme) (ξ : X.scheme) (hb : b.f y = ξ), R.IsGenericSingularPoint Y y → R.IsGenericSingularPoint X ξ →
    ∀ J : (R.localScheme X ξ).IdealSheafData, R.IsResolvingLocalCenter Y y (J.comap (R.localSchemeMapOfEq b y ξ hb)) → R.IsResolvingLocalCenter X ξ J

end LocalChoice

namespace Ingredients

open LocalChoice

def GenericOfAdmissible : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (j : ℕ) (R : FunctorialBlowupTower k j),
    _root_.Desingularization.FunctorialResolution.LocalChoice.GenericOfAdmissible R

def TowerIdealDescent : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (j : ℕ) (R : FunctorialBlowupTower k j),
    _root_.Desingularization.FunctorialResolution.LocalChoice.TowerIdealDescent R

def MapComapIdentity : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (j : ℕ) (R : FunctorialBlowupTower k j),
    _root_.Desingularization.FunctorialResolution.LocalChoice.MapComapIdentity R

def AdmissibleAscends : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (j : ℕ) (R : FunctorialBlowupTower k j),
    _root_.Desingularization.FunctorialResolution.LocalChoice.AdmissibleAscends R

def AdmissibleDescends : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (j : ℕ) (R : FunctorialBlowupTower k j),
    _root_.Desingularization.FunctorialResolution.LocalChoice.AdmissibleDescends R

end Ingredients

namespace LocalChoice

variable {k : Type u} [Field k] {j : ℕ} (R : FunctorialBlowupTower k j)

structure MarkedPoint where
  variety : Desingularization.Functorial.Variety k
  point : variety.scheme
  isGeneric : R.IsGenericSingularPoint variety point

def Related (o₁ o₂ : MarkedPoint R) : Prop :=
  ∃ (Y : Desingularization.Functorial.Variety k) (y : Y.scheme) (_ : R.IsGenericSingularPoint Y y) (c : SmoothMorphism Y o₁.variety) (d : SmoothMorphism Y o₂.variety), c.f y = o₁.point ∧ d.f y = o₂.point

variable {R}

private lemma smoothMorphism_id_apply (V : Desingularization.Functorial.Variety k) (x : V.scheme) :
    (SmoothMorphism.id V).f x = x := by
  rw [SmoothMorphism.id_f]
  rfl

private lemma smoothMorphism_comp_apply {X Y Z : Desingularization.Functorial.Variety k} (c : SmoothMorphism Z Y)
    (a : SmoothMorphism Y X) (z : Z.scheme) : (c.comp a).f z = a.f (c.f z) := by
  rw [SmoothMorphism.comp_f]
  rfl

lemma related_refl (o : MarkedPoint R) : Related R o o := by
  unfold Related
  exact ⟨o.variety, o.point, o.isGeneric, SmoothMorphism.id _, SmoothMorphism.id _,
    smoothMorphism_id_apply _ _, smoothMorphism_id_apply _ _⟩

lemma related_symm {o₁ o₂ : MarkedPoint R} : Related R o₁ o₂ → Related R o₂ o₁ := by
  unfold Related
  rintro ⟨Y, y, hy, c, d, hc, hd⟩
  exact ⟨Y, y, hy, d, c, hd, hc⟩

lemma related_trans (hSpan : CommonRoofExists R) {o₁ o₂ o₃ : MarkedPoint R} : Related R o₁ o₂ → Related R o₂ o₃ → Related R o₁ o₃ := by
  unfold Related
  rintro ⟨Y, y, hy, c, d, hc, hd⟩ ⟨Y', y', hy', c', d', hc', hd'⟩
  obtain ⟨Z, e, g, z, hz, he, hg, -⟩ := hSpan Y o₂.variety Y' d c' y y' hy hy' (hd.trans hc'.symm)
  refine ⟨Z, z, hz, e.comp c, g.comp d', ?_, ?_⟩
  · rw [smoothMorphism_comp_apply, he, hc]
  · rw [smoothMorphism_comp_apply, hg, hd']

def relatedSetoid (hSpan : CommonRoofExists R) : Setoid (MarkedPoint R) :=
  ⟨Related R, ⟨related_refl, related_symm, related_trans hSpan⟩⟩

variable (R)

structure Anchor where
  variety : Desingularization.Functorial.Variety k
  point : variety.scheme
  isGeneric : R.IsGenericSingularPoint variety point
  ideal : (R.localScheme variety point).IdealSheafData
  admissible : R.IsResolvingLocalCenter variety point ideal
  invariant : R.IsInvariantLocalCenter variety point ideal

variable {R}

def Anchor.toMarkedPoint (A : Anchor R) : MarkedPoint R := ⟨A.variety, A.point, A.isGeneric⟩

lemma exists_anchor_related (hGen : GenericOfAdmissible R) (hLoc : HasInvariantLocalCenters R) (o : MarkedPoint R) :
    ∃ A : Anchor R, Related R o A.toMarkedPoint := by
  obtain ⟨W, a, w, haw, J, hJ, hInv⟩ := hLoc o.variety o.point o.isGeneric
  have hw : R.IsGenericSingularPoint W w := hGen o.variety W a w o.point haw o.isGeneric J hJ
  refine ⟨⟨W, w, hw, J, hJ, hInv⟩, ?_⟩
  unfold Related
  exact ⟨W, w, hw, a, SmoothMorphism.id W, haw, smoothMorphism_id_apply W w⟩

structure SmoothRoof (o : MarkedPoint R) (A : Anchor R) where
  apex : Desingularization.Functorial.Variety k
  apexPoint : apex.scheme
  apexPoint_isGeneric : R.IsGenericSingularPoint apex apexPoint
  toPoint : SmoothMorphism apex o.variety
  toAnchor : SmoothMorphism apex A.variety
  map_apexPoint_point : toPoint.f apexPoint = o.point
  map_apexPoint_anchor : toAnchor.f apexPoint = A.point

lemma nonempty_smoothRoof {o : MarkedPoint R} {A : Anchor R} (h : Related R o A.toMarkedPoint) : Nonempty (SmoothRoof o A) := by
  unfold Related at h
  obtain ⟨Y, y, hy, c, d, hc, hd⟩ := h
  exact ⟨⟨Y, y, hy, c, d, hc, hd⟩⟩

variable {o : MarkedPoint R} {A : Anchor R}

noncomputable def SmoothRoof.descendedIdeal (s : SmoothRoof o A) : (R.localScheme o.variety o.point).IdealSheafData :=
  (A.ideal.comap (R.localSchemeMapOfEq s.toAnchor s.apexPoint A.point s.map_apexPoint_anchor)).map (R.localSchemeMapOfEq s.toPoint s.apexPoint o.point s.map_apexPoint_point)

lemma anchor_ideal_comap_comp (A : Anchor R) {Y Z : Desingularization.Functorial.Variety k} (a : SmoothMorphism Y A.variety) (y : Y.scheme) (ha : a.f y = A.point) (z : Z.scheme)
    (hz : R.IsGenericSingularPoint Z z) (c d : SmoothMorphism Z Y) (hc : c.f z = y) (hd : d.f z = y) :
    (A.ideal.comap (R.localSchemeMapOfEq a y A.point ha)).comap (R.localSchemeMapOfEq c z y hc) =
      (A.ideal.comap (R.localSchemeMapOfEq a y A.point ha)).comap (R.localSchemeMapOfEq d z y hd) := by
  have hca : (c.comp a).f z = A.point := by rw [smoothMorphism_comp_apply, hc, ha]
  have hda : (d.comp a).f z = A.point := by rw [smoothMorphism_comp_apply, hd, ha]
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
    ← R.localMapAt_comp c a z y A.point hc ha, ← R.localMapAt_comp d a z y A.point hd ha]
  exact A.invariant Z z hz (c.comp a) (d.comp a) hca hda

lemma roof_admissible (hUp : AdmissibleAscends R) (s : SmoothRoof o A) :
    R.IsResolvingLocalCenter s.apex s.apexPoint (A.ideal.comap (R.localSchemeMapOfEq s.toAnchor s.apexPoint A.point s.map_apexPoint_anchor)) := by
  exact hUp A.variety s.apex s.toAnchor s.apexPoint A.point s.map_apexPoint_anchor s.apexPoint_isGeneric
    A.isGeneric A.ideal A.admissible

lemma descendedIdeal_comap (hDesc : TowerIdealDescent R) (hUp : AdmissibleAscends R) (s : SmoothRoof o A) :
    s.descendedIdeal.comap (R.localSchemeMapOfEq s.toPoint s.apexPoint o.point s.map_apexPoint_point) = A.ideal.comap (R.localSchemeMapOfEq s.toAnchor s.apexPoint A.point s.map_apexPoint_anchor) := by
  exact hDesc o.variety s.apex s.toPoint s.apexPoint o.point s.map_apexPoint_point s.apexPoint_isGeneric
    o.isGeneric _ (roof_admissible hUp s)
    (fun Z z hz c d hc hd _ => anchor_ideal_comap_comp A s.toAnchor s.apexPoint s.map_apexPoint_anchor z hz c d hc hd)

lemma comap_injective_of_map_comap (hFF : MapComapIdentity R) {X Y : Desingularization.Functorial.Variety k} (b : SmoothMorphism Y X) (y : Y.scheme) (ξ : X.scheme) (hb : b.f y = ξ)
    (hy : R.IsGenericSingularPoint Y y) (hξ : R.IsGenericSingularPoint X ξ) (J J' : (R.localScheme X ξ).IdealSheafData)
    (h : J.comap (R.localSchemeMapOfEq b y ξ hb) = J'.comap (R.localSchemeMapOfEq b y ξ hb)) : J = J' := by
  calc J = (J.comap (R.localSchemeMapOfEq b y ξ hb)).map (R.localSchemeMapOfEq b y ξ hb) :=
        (hFF X Y b y ξ hb hy hξ J).symm
    _ = (J'.comap (R.localSchemeMapOfEq b y ξ hb)).map (R.localSchemeMapOfEq b y ξ hb) := by rw [h]
    _ = J' := hFF X Y b y ξ hb hy hξ J'

lemma descendedIdeal_independent (hSpan : CommonRoofExists R) (hDesc : TowerIdealDescent R) (hFF : MapComapIdentity R)
    (hUp : AdmissibleAscends R) (s s' : SmoothRoof o A) : s.descendedIdeal = s'.descendedIdeal := by
  obtain ⟨Y, c, d, y, hy, hc, hd, hcd⟩ := hSpan s.apex o.variety s'.apex s.toPoint s'.toPoint s.apexPoint s'.apexPoint
    s.apexPoint_isGeneric s'.apexPoint_isGeneric (s.map_apexPoint_point.trans s'.map_apexPoint_point.symm)
  have h1 : (c.comp s.toPoint).f y = o.point := by rw [smoothMorphism_comp_apply, hc, s.map_apexPoint_point]
  have h2 : (d.comp s'.toPoint).f y = o.point := by rw [smoothMorphism_comp_apply, hd, s'.map_apexPoint_point]
  have hA1 : (c.comp s.toAnchor).f y = A.point := by rw [smoothMorphism_comp_apply, hc, s.map_apexPoint_anchor]
  have hA2 : (d.comp s'.toAnchor).f y = A.point := by rw [smoothMorphism_comp_apply, hd, s'.map_apexPoint_anchor]
  apply comap_injective_of_map_comap hFF (c.comp s.toPoint) y o.point h1 hy o.isGeneric
  have e1 : s.descendedIdeal.comap (R.localSchemeMapOfEq (c.comp s.toPoint) y o.point h1) =
      A.ideal.comap (R.localSchemeMapOfEq (c.comp s.toAnchor) y A.point hA1) := by
    rw [R.localMapAt_comp c s.toPoint y s.apexPoint o.point hc s.map_apexPoint_point,
      Scheme.IdealSheafData.comap_comp, descendedIdeal_comap hDesc hUp s, ← Scheme.IdealSheafData.comap_comp,
      ← R.localMapAt_comp c s.toAnchor y s.apexPoint A.point hc s.map_apexPoint_anchor]
  have e2 : s'.descendedIdeal.comap (R.localSchemeMapOfEq (c.comp s.toPoint) y o.point h1) =
      A.ideal.comap (R.localSchemeMapOfEq (d.comp s'.toAnchor) y A.point hA2) := by
    have hf : (c.comp s.toPoint).f = (d.comp s'.toPoint).f := by
      rw [SmoothMorphism.comp_f, SmoothMorphism.comp_f, hcd]
    rw [R.localMapAt_congr (c.comp s.toPoint) (d.comp s'.toPoint) hf y o.point h1 h2,
      R.localMapAt_comp d s'.toPoint y s'.apexPoint o.point hd s'.map_apexPoint_point,
      Scheme.IdealSheafData.comap_comp, descendedIdeal_comap hDesc hUp s', ← Scheme.IdealSheafData.comap_comp,
      ← R.localMapAt_comp d s'.toAnchor y s'.apexPoint A.point hd s'.map_apexPoint_anchor]
  rw [e1, e2]
  exact A.invariant Y y hy (c.comp s.toAnchor) (d.comp s'.toAnchor) hA1 hA2

end LocalChoice

end Desingularization.FunctorialResolution
