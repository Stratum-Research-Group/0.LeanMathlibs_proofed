import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {j : ℕ}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) : Type (u + 1) :=
  ∀ (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X), R.IsGenericSingular V ξ → (R.localScheme V ξ).IdealSheafData

section

variable {R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j} (J : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice R)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice.IsCanonical : Prop :=
  ∀ (V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) (w : W.X) (ξ : V.X) (ha : a.f w = ξ) (hw : R.IsGenericSingular W w) (hξ : R.IsGenericSingular V ξ),
    (J V ξ hξ).comap (R.localSchemeMapOfEq a w ξ ha) = J W w hw

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice.IsAdmissible : Prop := ∀ (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X) (h : R.IsGenericSingular V ξ), R.HasRegularBlowupOverClosedPoint V ξ (J V ξ h)

end

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.centerOfLocalChoice (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (J : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice R) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : ((R.T V).Y j).IdealSheafData :=
  ⨅ ξ : {ξ : V.X // R.IsGenericSingular V ξ},
    Scheme.Hom.ker ((J V ξ.1 ξ.2).subschemeι ≫ pullback.fst ((R.T V).p j) (V.X.fromSpecStalk ξ.1))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsExtensionByCenter (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (R' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} (j + 1)) (c : ∀ V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}, ((R.T V).Y j).IdealSheafData) :
    Prop :=
  ∀ V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}, ∃ e : ∀ i, i ≤ j → ((R'.T V).Y i ≅ (R.T V).Y i),
    (∀ i (hi : i ≤ j), (e i hi).hom ≫ (R.T V).p i = (R'.T V).p i) ∧
    (∀ i (hi : i < j), (R'.T V).π i ≫ (e i hi.le).hom = (e (i + 1) hi).hom ≫ (R.T V).π i) ∧
    (∀ i (hi : i < j), (R'.T V).c i = ((R.T V).c i).comap (e i hi.le).hom) ∧
    (R'.T V).c j = (c V).comap (e j le_rfl).hom

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExistsCanonicalLocalChoice : Prop :=
  ∀ (j : ℕ) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyCanonical R → ∃ J : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice R, J.IsCanonical ∧ J.IsAdmissible

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterOfLocalChoiceRestrictsToStalks : Prop :=
  ∀ (j : ℕ) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (J : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice R), J.IsCanonical → J.IsAdmissible →
    ∀ (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X) (h : R.IsGenericSingular V ξ),
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.centerOfLocalChoice R J V).comap (pullback.fst ((R.T V).p j) (V.X.fromSpecStalk ξ)) = J V ξ h

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterOfLocalChoiceSmoothPullback : Prop :=
  ∀ (j : ℕ) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (J : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice R), J.IsCanonical → J.IsAdmissible →
    ∀ (V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.centerOfLocalChoice R J W = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.centerOfLocalChoice R J V).comap (R.map a j)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRuleExtends : Prop :=
  ∀ (j : ℕ) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (J : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice R), J.IsCanonical → J.IsAdmissible →
    ∃ R' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} (j + 1), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsExtensionByCenter R R' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.centerOfLocalChoice R J)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDrops : Prop :=
  ∀ (j : ℕ) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (J : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice R) (R' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} (j + 1)), J.IsCanonical → J.IsAdmissible →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsExtensionByCenter R R' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.centerOfLocalChoice R J) →
    ∀ V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}, R'.singularImage V ⊆ R.singularImage V ∧ ∀ ξ : V.X, R.IsGenericSingular V ξ → ξ ∉ R'.singularImage V

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusClosed : Prop :=
  ∀ (j : ℕ) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}), IsClosed (R.singularImage V)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.InitialTowerRuleExists : Prop := Nonempty (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} 0)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StratificationTerminatesByDimension : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X] [QuasiSober X] [T0Space X] (S : ℕ → Set X),
    (∀ j, IsClosed (S j)) → interior (S 0) = ∅ →
    (∀ j, S (j + 1) ⊆ S j ∧ ∀ ξ ∈ S j, (∀ x ∈ S j, x ⤳ ξ → x = ξ) → ξ ∉ S (j + 1)) →
    ∀ j : ℕ, topologicalKrullDim X ≤ (j : WithBot ℕ∞) → S j = ∅

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothSpansOfGenericPoints : Prop :=
  ∀ (j : ℕ) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (X₁ X₂ X₃ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom X₁ X₂) (b : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom X₃ X₂) (ξ₁ : X₁.X)
    (ξ₃ : X₃.X), R.IsGenericSingular X₁ ξ₁ → R.IsGenericSingular X₃ ξ₃ → a.f ξ₁ = b.f ξ₃ →
    ∃ (Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y X₁) (d : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y X₃) (y : Y.X),
      R.IsGenericSingular Y y ∧ c.f y = ξ₁ ∧ d.f y = ξ₃ ∧ c.f ≫ a.f = d.f ≫ b.f

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityInvariantUnderSmooth : Prop :=
  ∀ (V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) (w : W.X),
    IsRegularLocalRing (W.X.presheaf.stalk w) ↔ IsRegularLocalRing (V.X.presheaf.stalk (a.f w))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietyRegularLocusOpen : Prop :=
  ∀ V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}, IsOpen {x : V.X | IsRegularLocalRing (V.X.presheaf.stalk x)}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FunctorialResolutionIntOfSteps : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExistsCanonicalLocalChoice.{u} → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterOfLocalChoiceRestrictsToStalks.{u} → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterOfLocalChoiceSmoothPullback.{u} → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRuleExtends.{u} → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDrops.{u} → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusClosed.{u} → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.InitialTowerRuleExists.{u} →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StratificationTerminatesByDimension.{u} → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FunctorialResolutionIntOfLocallyCanonical.{u}

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice
