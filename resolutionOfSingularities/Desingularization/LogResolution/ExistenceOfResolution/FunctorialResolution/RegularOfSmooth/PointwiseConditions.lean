import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.SmoothHomComposition
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.PointwiseConditions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.SpansAt : Prop :=
  ∀ (X₁ X₂ X₃ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom X₁ X₂) (b : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom X₃ X₂) (ξ₁ : X₁.X) (ξ₃ : X₃.X),
    R.IsGenericSingular X₁ ξ₁ → R.IsGenericSingular X₃ ξ₃ → a.f ξ₁ = b.f ξ₃ →
    ∃ (Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y X₁) (d : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y X₃) (y : Y.X),
      R.IsGenericSingular Y y ∧ c.f y = ξ₁ ∧ d.f y = ξ₃ ∧ c.f ≫ a.f = d.f ≫ b.f

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.GenericityAt : Prop :=
  ∀ (V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) (w : W.X) (ξ : V.X), a.f w = ξ → R.IsGenericSingular V ξ →
    ∀ J : (R.localScheme W w).IdealSheafData, R.HasRegularBlowupOverClosedPoint W w J → R.IsGenericSingular W w

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.TowerDescentAt : Prop :=
  ∀ (X Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (b : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y X) (y : Y.X) (ξ : X.X) (hb : b.f y = ξ), R.IsGenericSingular Y y → R.IsGenericSingular X ξ →
    ∀ I : (R.localScheme Y y).IdealSheafData, R.HasRegularBlowupOverClosedPoint Y y I →
    (∀ (Z : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (z : Z.X), R.IsGenericSingular Z z → ∀ (c d : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Z Y) (hc : c.f z = y) (hd : d.f z = y),
      c.f ≫ b.f = d.f ≫ b.f → I.comap (R.localSchemeMapOfEq c z y hc) = I.comap (R.localSchemeMapOfEq d z y hd)) →
    (I.map (R.localSchemeMapOfEq b y ξ hb)).comap (R.localSchemeMapOfEq b y ξ hb) = I

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.FaithfulAt : Prop :=
  ∀ (X Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (b : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y X) (y : Y.X) (ξ : X.X) (hb : b.f y = ξ), R.IsGenericSingular Y y → R.IsGenericSingular X ξ →
    ∀ J : (R.localScheme X ξ).IdealSheafData, (J.comap (R.localSchemeMapOfEq b y ξ hb)).map (R.localSchemeMapOfEq b y ξ hb) = J

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.AdmissibleAscendsAt : Prop :=
  ∀ (X Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (b : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y X) (y : Y.X) (ξ : X.X) (hb : b.f y = ξ), R.IsGenericSingular Y y → R.IsGenericSingular X ξ →
    ∀ J : (R.localScheme X ξ).IdealSheafData, R.HasRegularBlowupOverClosedPoint X ξ J → R.HasRegularBlowupOverClosedPoint Y y (J.comap (R.localSchemeMapOfEq b y ξ hb))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.AdmissibleDescendsAt : Prop :=
  ∀ (X Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (b : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y X) (y : Y.X) (ξ : X.X) (hb : b.f y = ξ), R.IsGenericSingular Y y → R.IsGenericSingular X ξ →
    ∀ J : (R.localScheme X ξ).IdealSheafData, R.HasRegularBlowupOverClosedPoint Y y (J.comap (R.localSchemeMapOfEq b y ξ hb)) → R.HasRegularBlowupOverClosedPoint X ξ J

variable {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j)

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.GenericObject where
  variety : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}
  point : variety.X
  point_isGeneric : R.IsGenericSingular variety point

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.Related (o₁ o₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.GenericObject R) : Prop :=
  ∃ (Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (y : Y.X) (_ : R.IsGenericSingular Y y) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y o₁.variety) (d : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y o₂.variety), c.f y = o₁.point ∧ d.f y = o₂.point

variable {R}

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.related_refl (o : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.GenericObject R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.Related R o o := ⟨o.variety, o.point, o.point_isGeneric, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.smoothHomId _, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.smoothHomId _, rfl, rfl⟩

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.related_symm {o₁ o₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.GenericObject R} : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.Related R o₁ o₂ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.Related R o₂ o₁ := by
  rintro ⟨Y, y, hy, c, d, hc, hd⟩
  exact ⟨Y, y, hy, d, c, hd, hc⟩

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.related_trans (hSpan : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.SpansAt R) {o₁ o₂ o₃ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.GenericObject R} : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.Related R o₁ o₂ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.Related R o₂ o₃ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.Related R o₁ o₃ := by
  rintro ⟨Y, y, hy, c₁, d₁, hc₁, hd₁⟩ ⟨Y', y', hy', c₂, d₂, hc₂, hd₂⟩
  obtain ⟨Z, e, e', z, hz, hez, he'z, -⟩ := hSpan Y o₂.variety Y' d₁ c₂ y y' hy hy' (hd₁.trans hc₂.symm)
  refine ⟨Z, z, hz, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.smoothHomComp e c₁, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.smoothHomComp e' d₂, ?_, ?_⟩
  · show c₁.f (e.f z) = o₁.point
    rw [hez, hc₁]
  · show d₂.f (e'.f z) = o₃.point
    rw [he'z, hd₂]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.spanSetoid (hSpan : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.SpansAt R) : Setoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.GenericObject R) :=
  ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.Related R, ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.related_refl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.related_symm, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.related_trans hSpan⟩⟩

variable (R)

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.AnchoredIdeal where
  variety : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}
  point : variety.X
  point_isGeneric : R.IsGenericSingular variety point
  ideal : (R.localScheme variety point).IdealSheafData
  ideal_admissible : R.HasRegularBlowupOverClosedPoint variety point ideal
  ideal_invariant : R.IsLocalInvariant variety point ideal

variable {R}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.AnchoredIdeal.toGenericObject (A : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.AnchoredIdeal R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.GenericObject R := ⟨A.variety, A.point, A.point_isGeneric⟩

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.exists_anchoredIdeal_related (hGen : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.GenericityAt R) (hLoc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyCanonical R) (o : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.GenericObject R) :
    ∃ A : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.AnchoredIdeal R, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.Related R o A.toGenericObject := by
  obtain ⟨W, a, w, haw, J, hok, hinv⟩ := hLoc o.variety o.point o.point_isGeneric
  have hw : R.IsGenericSingular W w := hGen o.variety W a w o.point haw o.point_isGeneric J hok
  exact ⟨⟨W, w, hw, J, hok, hinv⟩, W, w, hw, a, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.smoothHomId W, haw, rfl⟩

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.AnchorSpan (o : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.GenericObject R) (A : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.AnchoredIdeal R) where
  variety : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}
  point : variety.X
  point_isGeneric : R.IsGenericSingular variety point
  toObject : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom variety o.variety
  toAnchor : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom variety A.variety
  toObject_apply_point : toObject.f point = o.point
  toAnchor_apply_point : toAnchor.f point = A.point

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.nonempty_anchorSpan {o : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.GenericObject R} {A : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.AnchoredIdeal R} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.Related R o A.toGenericObject) : Nonempty (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.AnchorSpan o A) := by
  obtain ⟨Y, y, hy, c, d, hc, hd⟩ := h
  exact ⟨⟨Y, y, hy, c, d, hc, hd⟩⟩

variable {o : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.GenericObject R} {A : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.AnchoredIdeal R}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.AnchorSpan.ideal (s : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.AnchorSpan o A) : (R.localScheme o.variety o.point).IdealSheafData :=
  (A.ideal.comap (R.localSchemeMapOfEq s.toAnchor s.point A.point s.toAnchor_apply_point)).map (R.localSchemeMapOfEq s.toObject s.point o.point s.toObject_apply_point)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.comap_comap_invariant (A : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.AnchoredIdeal R) {Y Z : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y A.variety) (y : Y.X) (ha : a.f y = A.point) (z : Z.X)
    (hz : R.IsGenericSingular Z z) (c d : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Z Y) (hc : c.f z = y) (hd : d.f z = y) :
    (A.ideal.comap (R.localSchemeMapOfEq a y A.point ha)).comap (R.localSchemeMapOfEq c z y hc) =
      (A.ideal.comap (R.localSchemeMapOfEq a y A.point ha)).comap (R.localSchemeMapOfEq d z y hd) := by
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
    ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localSchemeMapOfEq_smoothHomComp R c a z y A.point hc ha, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localSchemeMapOfEq_smoothHomComp R d a z y A.point hd ha]
  exact A.ideal_invariant Z z hz _ _ _ _

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.admissible_pullback_anchor (hUp : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.AdmissibleAscendsAt R) (s : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.AnchorSpan o A) :
    R.HasRegularBlowupOverClosedPoint s.variety s.point (A.ideal.comap (R.localSchemeMapOfEq s.toAnchor s.point A.point s.toAnchor_apply_point)) :=
  hUp A.variety s.variety s.toAnchor s.point A.point s.toAnchor_apply_point s.point_isGeneric A.point_isGeneric A.ideal A.ideal_admissible

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.spanIdeal_comap (hDesc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.TowerDescentAt R) (hUp : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.AdmissibleAscendsAt R) (s : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.AnchorSpan o A) :
    s.ideal.comap (R.localSchemeMapOfEq s.toObject s.point o.point s.toObject_apply_point) = A.ideal.comap (R.localSchemeMapOfEq s.toAnchor s.point A.point s.toAnchor_apply_point) :=
  hDesc o.variety s.variety s.toObject s.point o.point s.toObject_apply_point s.point_isGeneric o.point_isGeneric _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.admissible_pullback_anchor hUp s)
    (fun _ z hz c d hc hd _ ↦ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.comap_comap_invariant A s.toAnchor s.point s.toAnchor_apply_point z hz c d hc hd)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.comap_injective (hFF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.FaithfulAt R) {X Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (b : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y X) (y : Y.X) (ξ : X.X) (hb : b.f y = ξ)
    (hy : R.IsGenericSingular Y y) (hξ : R.IsGenericSingular X ξ) (J J' : (R.localScheme X ξ).IdealSheafData)
    (h : J.comap (R.localSchemeMapOfEq b y ξ hb) = J'.comap (R.localSchemeMapOfEq b y ξ hb)) : J = J' := by
  rw [← hFF X Y b y ξ hb hy hξ J, ← hFF X Y b y ξ hb hy hξ J', h]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.spanIdeal_independent (hSpan : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.SpansAt R) (hDesc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.TowerDescentAt R) (hFF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.FaithfulAt R)
    (hUp : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.AdmissibleAscendsAt R) (s s' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.AnchorSpan o A) : s.ideal = s'.ideal := by
  obtain ⟨Z, e, e', z, hz, hez, he'z, hw⟩ :=
    hSpan s.variety o.variety s'.variety s.toObject s'.toObject s.point s'.point s.point_isGeneric s'.point_isGeneric (s.toObject_apply_point.trans s'.toObject_apply_point.symm)
  have hzξ : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.smoothHomComp e s.toObject).f z = o.point := by show s.toObject.f (e.f z) = o.point; rw [hez, s.toObject_apply_point]
  have hzξ' : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.smoothHomComp e' s'.toObject).f z = o.point := by show s'.toObject.f (e'.f z) = o.point; rw [he'z, s'.toObject_apply_point]
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.comap_injective hFF (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.smoothHomComp e s.toObject) z o.point hzξ hz o.point_isGeneric
  have h1 : s.ideal.comap (R.localSchemeMapOfEq (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.smoothHomComp e s.toObject) z o.point hzξ) =
      (A.ideal.comap (R.localSchemeMapOfEq s.toAnchor s.point A.point s.toAnchor_apply_point)).comap (R.localSchemeMapOfEq e z s.point hez) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localSchemeMapOfEq_smoothHomComp R e s.toObject z s.point o.point hez s.toObject_apply_point, Scheme.IdealSheafData.comap_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.spanIdeal_comap hDesc hUp]
  have h2 : s'.ideal.comap (R.localSchemeMapOfEq (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.smoothHomComp e' s'.toObject) z o.point hzξ') =
      (A.ideal.comap (R.localSchemeMapOfEq s'.toAnchor s'.point A.point s'.toAnchor_apply_point)).comap (R.localSchemeMapOfEq e' z s'.point he'z) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localSchemeMapOfEq_smoothHomComp R e' s'.toObject z s'.point o.point he'z s'.toObject_apply_point, Scheme.IdealSheafData.comap_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.spanIdeal_comap hDesc hUp]
  have hg : R.localSchemeMapOfEq (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.smoothHomComp e s.toObject) z o.point hzξ = R.localSchemeMapOfEq (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.smoothHomComp e' s'.toObject) z o.point hzξ' :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localSchemeMapOfEq_congr R _ _ (by simp [hw]) z o.point hzξ hzξ'
  rw [h1, hg, h2, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
    ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localSchemeMapOfEq_smoothHomComp R e s.toAnchor z s.point A.point hez s.toAnchor_apply_point, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.localSchemeMapOfEq_smoothHomComp R e' s'.toAnchor z s'.point A.point he'z s'.toAnchor_apply_point]
  exact A.ideal_invariant Z z hz _ _ _ _

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.PointwiseConditions
