import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution

structure IntVariety where
  X : Scheme.{u}
  s : X ⟶ Spec uliftInt.{u}
  reduced : IsReduced X
  separated : IsSeparated s
  lft : LocallyOfFiniteType s
  qc : QuasiCompact s

structure IntVarietySmoothHom (W V : IntVariety.{u}) where
  f : W.X ⟶ V.X
  smooth : Smooth f

def IsResolutionTower (V : IntVariety.{u}) (T : TowerOfBlowups V.X) (j : ℕ) : Prop :=
  ∃ R : V.X.Opens, (∀ x : V.X, x ∈ R ↔ IsRegularLocalRing (V.X.presheaf.stalk x)) ∧
    ∀ i : ℕ, (((T.c i).support : Set (T.Y i)) ⊆ T.p i ⁻¹' nonRegularLocus V.X) ∧
      IsNowhereDense ((T.c i).support : Set (T.Y i)) ∧ (j ≤ i → T.c i = ⊤) ∧
      IsProper (T.p i) ∧ IsReduced (T.Y i) ∧ Dense ((T.p i ⁻¹ᵁ R : (T.Y i).Opens) : Set (T.Y i)) ∧
      IsIso (T.p i ∣_ R)

def IsTowerPullback {V W : IntVariety.{u}} (T : TowerOfBlowups V.X) (T' : TowerOfBlowups W.X) (f : W.X ⟶ V.X) : Prop :=
  ∃ g : ∀ i, T'.Y i ⟶ T.Y i,
    ∀ i, IsPullback (g i) (T'.p i) (T.p i) f ∧
      (∀ h : T'.Y i ⟶ T.Y i, h ≫ T.p i = T'.p i ≫ f → h = g i) ∧
      T'.π i ≫ g i = g (i + 1) ≫ T.π i ∧
      T'.c i = (T.c i).comap (g i)

structure TowerRule (j : ℕ) where
  T : ∀ V : IntVariety.{u}, TowerOfBlowups V.X
  ok : ∀ V : IntVariety.{u}, IsResolutionTower V (T V) j
  func : ∀ (V W : IntVariety.{u}) (a : IntVarietySmoothHom W V), IsTowerPullback (T V) (T W) a.f
  covers : ∀ V : IntVariety.{u}, 0 < j → nonRegularLocus V.X ⊆ (T V).p 0 '' ((T V).c 0).support

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution
