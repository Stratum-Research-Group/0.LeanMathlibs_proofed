import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FunctorialResolutionOverInt : Prop :=
  ∃ T : ∀ V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerOfBlowups V.X,
    (∀ V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}, ∃ R : V.X.Opens, (∀ x : V.X, x ∈ R ↔ IsRegularLocalRing (V.X.presheaf.stalk x)) ∧
      ∀ i : ℕ,
        ((((T V).c i).support : Set ((T V).Y i)) ⊆ (T V).p i ⁻¹' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.nonRegularLocus V.X) ∧
        IsNowhereDense (((T V).c i).support : Set ((T V).Y i)) ∧
        (topologicalKrullDim V.X ≤ (i : WithBot ℕ∞) → (T V).c i = ⊤) ∧
        (topologicalKrullDim V.X ≤ (i : WithBot ℕ∞) →
          ∀ y : (T V).Y i, IsRegularLocalRing (((T V).Y i).presheaf.stalk y)) ∧
        IsProper ((T V).p i) ∧ IsReduced ((T V).Y i) ∧
        Dense (((T V).p i ⁻¹ᵁ R : ((T V).Y i).Opens) : Set ((T V).Y i)) ∧
        IsIso ((T V).p i ∣_ R)) ∧
    ∀ (V V' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (f : V'.X ⟶ V.X), Smooth f →
      ∃ g : ∀ i, (T V').Y i ⟶ (T V).Y i,
        ∀ i, IsPullback (g i) ((T V').p i) ((T V).p i) f ∧
          (∀ h : (T V').Y i ⟶ (T V).Y i, h ≫ (T V).p i = (T V').p i ≫ f → h = g i) ∧
          (T V').π i ≫ g i = g (i + 1) ≫ (T V).π i ∧
          (T V').c i = ((T V).c i).comap (g i)

section

variable {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.map {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) (i : ℕ) : (R.T W).Y i ⟶ (R.T V).Y i :=
  Classical.choose (R.func V W a) i

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.singularImage (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : Set V.X := (R.T V).p j '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.nonRegularLocus ((R.T V).Y j)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.IsGenericSingular (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X) : Prop :=
  ξ ∈ R.singularImage V ∧ ∀ x ∈ R.singularImage V, x ⤳ ξ → x = ξ

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.localScheme (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X) : Scheme.{u} :=
  pullback ((R.T V).p j) (V.X.fromSpecStalk ξ)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.localSchemeToSpecStalk (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X) : R.localScheme V ξ ⟶ Spec (V.X.presheaf.stalk ξ) :=
  pullback.snd _ _

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.localSchemeMap {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) (w : W.X) : R.localScheme W w ⟶ R.localScheme V (a.f w) :=
  pullback.map _ _ _ _ (R.map a j) (Spec.map (a.f.stalkMap w)) a.f
    ((Classical.choose_spec (R.func V W a) j).1.w).symm
    (Scheme.SpecMap_stalkMap_fromSpecStalk a.f).symm

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.localSchemeMapOfEq {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) (w : W.X) (ξ : V.X) (h : a.f w = ξ) :
    R.localScheme W w ⟶ R.localScheme V ξ :=
  match ξ, h with
  | _, rfl => R.localSchemeMap a w

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.HasRegularBlowupOverClosedPoint (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X) (J : (R.localScheme V ξ).IdealSheafData) : Prop :=
  ((J.support : Set (R.localScheme V ξ)) ⊆ R.localSchemeToSpecStalk V ξ ⁻¹' {IsLocalRing.closedPoint (V.X.presheaf.stalk ξ)}) ∧
    ∃ (B : Scheme.{u}) (π : B ⟶ R.localScheme V ξ), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π J ∧ ∀ b : B, IsRegularLocalRing (B.presheaf.stalk b)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.IsLocalInvariant (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X) (J : (R.localScheme V ξ).IdealSheafData) : Prop :=
  ∀ (Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (y : Y.X), R.IsGenericSingular Y y → ∀ (a b : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y V) (ha : a.f y = ξ) (hb : b.f y = ξ),
    J.comap (R.localSchemeMapOfEq a y ξ ha) = J.comap (R.localSchemeMapOfEq b y ξ hb)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.IsLocalEtaleInvariant (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X) (J : (R.localScheme V ξ).IdealSheafData) : Prop :=
  ∀ (Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (y : Y.X), R.IsGenericSingular Y y → ∀ (a b : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y V), Etale a.f → Etale b.f →
    ∀ (ha : a.f y = ξ) (hb : b.f y = ξ),
    J.comap (R.localSchemeMapOfEq a y ξ ha) = J.comap (R.localSchemeMapOfEq b y ξ hb)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.IsLocallyCanonicalAt (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X) : Prop :=
  ∃ (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) (w : W.X) (_ : a.f w = ξ) (J : (R.localScheme W w).IdealSheafData),
    R.HasRegularBlowupOverClosedPoint W w J ∧ R.IsLocalInvariant W w J

end

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyCanonical {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) : Prop :=
  ∀ (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X), R.IsGenericSingular V ξ → R.IsLocallyCanonicalAt V ξ

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyCanonicalCharZero {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) : Prop :=
  ∀ (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X), R.IsGenericSingular V ξ → CharZero (V.X.residueField ξ) → R.IsLocallyCanonicalAt V ξ

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyCanonicalCharP (p : ℕ) {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) : Prop :=
  ∀ (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X), R.IsGenericSingular V ξ → CharP (V.X.residueField ξ) p → R.IsLocallyCanonicalAt V ξ

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AllTowerRulesLocallyCanonical : Prop := ∀ (j : ℕ) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyCanonical R

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FunctorialResolutionIntOfLocallyCanonical : Prop := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AllTowerRulesLocallyCanonical.{u} → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FunctorialResolutionOverInt.{u}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AllLocallyCanonicalCharZero : Prop := ∀ (j : ℕ) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyCanonicalCharZero R

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalInvariantOfEtaleInvariant : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (j : ℕ) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X)
    (J : (R.localScheme V ξ).IdealSheafData), R.IsGenericSingular V ξ → CharP (V.X.residueField ξ) p →
    ((J.support : Set (R.localScheme V ξ)) ⊆ R.localSchemeToSpecStalk V ξ ⁻¹' {IsLocalRing.closedPoint (V.X.presheaf.stalk ξ)}) →
    R.IsLocalEtaleInvariant V ξ J → R.IsLocalInvariant V ξ J

end

end Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
