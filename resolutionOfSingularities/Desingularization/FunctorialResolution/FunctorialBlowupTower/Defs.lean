import Desingularization.Functorial.BlowupTower.VarietiesAndBlowupTowers
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.SingleBlowup.BlowupResolutions Desingularization.Functorial

universe u

namespace Desingularization.FunctorialResolution

structure SmoothMorphism {k : Type u} [Field k] (W V : Desingularization.Functorial.Variety k) where
  f : W.scheme ⟶ V.scheme
  smooth : Smooth f
  overK : f ≫ V.structureMap = W.structureMap

variable {k : Type u} [Field k]

def IsAdmissibleTowerOfLength (V : Desingularization.Functorial.Variety k) (T : Desingularization.Functorial.BlowupTower V.scheme) (j : ℕ) : Prop :=
  ∃ R : V.scheme.Opens, (∀ x : V.scheme, x ∈ R ↔ IsRegularLocalRing (V.scheme.presheaf.stalk x)) ∧
    ∀ i : ℕ, (((T.center i).support : Set (T.stage i)) ⊆ T.toBase i ⁻¹' Desingularization.SingleBlowup.BlowupResolutions.nonRegularLocus V.scheme) ∧
      IsNowhereDense ((T.center i).support : Set (T.stage i)) ∧ (j ≤ i → T.center i = ⊤) ∧
      IsProper (T.toBase i) ∧ IsReduced (T.stage i) ∧ Dense ((T.toBase i ⁻¹ᵁ R : (T.stage i).Opens) : Set (T.stage i)) ∧
      IsIso (T.toBase i ∣_ R)

def IsTowerPullback {V W : Desingularization.Functorial.Variety k} (T : Desingularization.Functorial.BlowupTower V.scheme) (T' : Desingularization.Functorial.BlowupTower W.scheme) (f : W.scheme ⟶ V.scheme) : Prop :=
  ∃ g : ∀ i, T'.stage i ⟶ T.stage i,
    ∀ i, IsPullback (g i) (T'.toBase i) (T.toBase i) f ∧
      (∀ h : T'.stage i ⟶ T.stage i, h ≫ T.toBase i = T'.toBase i ≫ f → h = g i) ∧
      T'.blowupMap i ≫ g i = g (i + 1) ≫ T.blowupMap i ∧
      T'.center i = (T.center i).comap (g i)

structure FunctorialBlowupTower (k : Type u) [Field k] (j : ℕ) where
  T : ∀ V : Desingularization.Functorial.Variety k, Desingularization.Functorial.BlowupTower V.scheme
  ok : ∀ V : Desingularization.Functorial.Variety k, IsAdmissibleTowerOfLength V (T V) j
  func : ∀ (V W : Desingularization.Functorial.Variety k) (a : SmoothMorphism W V), IsTowerPullback (T V) (T W) a.f
  covers : ∀ V : Desingularization.Functorial.Variety k, 0 < j → Desingularization.SingleBlowup.BlowupResolutions.nonRegularLocus V.scheme ⊆ (T V).toBase 0 '' ((T V).center 0).support

namespace FunctorialBlowupTower

variable {j : ℕ} (R : FunctorialBlowupTower k j)

noncomputable def map {V W : Desingularization.Functorial.Variety k} (a : SmoothMorphism W V) (i : ℕ) : (R.T W).stage i ⟶ (R.T V).stage i :=
  Classical.choose (R.func V W a) i

def singularImage (V : Desingularization.Functorial.Variety k) : Set V.scheme := (R.T V).toBase j '' Desingularization.SingleBlowup.BlowupResolutions.nonRegularLocus ((R.T V).stage j)

def IsGenericSingularPoint (V : Desingularization.Functorial.Variety k) (ξ : V.scheme) : Prop :=
  ξ ∈ R.singularImage V ∧ ∀ x ∈ R.singularImage V, x ⤳ ξ → x = ξ

noncomputable def localScheme (V : Desingularization.Functorial.Variety k) (ξ : V.scheme) : Scheme.{u} :=
  pullback ((R.T V).toBase j) (V.scheme.fromSpecStalk ξ)

noncomputable def localSchemeToSpecStalk (V : Desingularization.Functorial.Variety k) (ξ : V.scheme) : R.localScheme V ξ ⟶ Spec (V.scheme.presheaf.stalk ξ) :=
  pullback.snd _ _

noncomputable def localSchemeMap {V W : Desingularization.Functorial.Variety k} (a : SmoothMorphism W V) (w : W.scheme) : R.localScheme W w ⟶ R.localScheme V (a.f w) :=
  pullback.map _ _ _ _ (R.map a j) (Spec.map (a.f.stalkMap w)) a.f
    ((Classical.choose_spec (R.func V W a) j).1.w).symm
    (Scheme.SpecMap_stalkMap_fromSpecStalk a.f).symm

noncomputable def localSchemeMapOfEq {V W : Desingularization.Functorial.Variety k} (a : SmoothMorphism W V) (w : W.scheme) (ξ : V.scheme) (h : a.f w = ξ) :
    R.localScheme W w ⟶ R.localScheme V ξ :=
  match ξ, h with
  | _, rfl => R.localSchemeMap a w

def IsResolvingLocalCenter (V : Desingularization.Functorial.Variety k) (ξ : V.scheme) (J : (R.localScheme V ξ).IdealSheafData) : Prop :=
  ((J.support : Set (R.localScheme V ξ)) ⊆ R.localSchemeToSpecStalk V ξ ⁻¹' {IsLocalRing.closedPoint (V.scheme.presheaf.stalk ξ)}) ∧
    ∃ (B : Scheme.{u}) (π : B ⟶ R.localScheme V ξ), Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π J ∧ ∀ b : B, IsRegularLocalRing (B.presheaf.stalk b)

def IsInvariantLocalCenter (V : Desingularization.Functorial.Variety k) (ξ : V.scheme) (J : (R.localScheme V ξ).IdealSheafData) : Prop :=
  ∀ (Y : Desingularization.Functorial.Variety k) (y : Y.scheme), R.IsGenericSingularPoint Y y → ∀ (a b : SmoothMorphism Y V) (ha : a.f y = ξ) (hb : b.f y = ξ),
    J.comap (R.localSchemeMapOfEq a y ξ ha) = J.comap (R.localSchemeMapOfEq b y ξ hb)

end FunctorialBlowupTower

def HasInvariantLocalCenters {j : ℕ} (R : FunctorialBlowupTower k j) : Prop :=
  ∀ (V : Desingularization.Functorial.Variety k) (ξ : V.scheme), R.IsGenericSingularPoint V ξ →
    ∃ (W : Desingularization.Functorial.Variety k) (a : SmoothMorphism W V) (w : W.scheme) (_ : a.f w = ξ) (J : (R.localScheme W w).IdealSheafData),
      R.IsResolvingLocalCenter W w J ∧ R.IsInvariantLocalCenter W w J

def AllRulesHaveInvariantLocalCenters : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (j : ℕ) (R : FunctorialBlowupTower k j),
    HasInvariantLocalCenters R

def FunctorialResolutionOfInvariantLocalCenters : Prop := AllRulesHaveInvariantLocalCenters.{u} → Desingularization.Functorial.HasFunctorialResolution.{u}

end Desingularization.FunctorialResolution
