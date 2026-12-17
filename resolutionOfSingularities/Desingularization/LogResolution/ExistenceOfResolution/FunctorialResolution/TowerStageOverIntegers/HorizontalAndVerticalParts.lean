import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.SingularLocusAndCenters
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.StageConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowupsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.HorizontalAndVerticalParts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime (X : Scheme.{u}) (p : ℕ) : Set X := {x | ((p : ℕ) : X.presheaf.stalk x) = 0}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.VerticalResolutionExists (p : ℕ) [Fact p.Prime] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.SingularLocusIdealComap.{u} → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HasFunctorialResolutionCharP.{u} →
  ∀ (j : ℕ) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (w : W.X), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsShrunkNeighborhood R p W w →
  ∀ (XX : Scheme.{u}) (q : XX ⟶ (R.T W).Y j), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsCanonicalNormalizedBlowup R p W q →
  ∃ (Jv : XX.IdealSheafData) (Xv : Scheme.{u}) (πv : Xv ⟶ XX),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup πv Jv ∧ (∀ x : Xv, πv x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p → IsRegularLocalRing (Xv.presheaf.stalk x)) ∧
    (Jv.support : Set XX) ⊆ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).comap q).support ∩ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p ∧
    IsNowhereDense (Jv.support : Set XX) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsEtaleLocalInvariant R W w q Jv

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.GlueHorizontalAndVerticalResolutions (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (j : ℕ) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (w : W.X), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsShrunkNeighborhood R p W w →
  ∀ (XX : Scheme.{u}) (q : XX ⟶ (R.T W).Y j), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsCanonicalNormalizedBlowup R p W q →
  ∀ (Jf Jv : XX.IdealSheafData) (Xf Xv : Scheme.{u}) (πf : Xf ⟶ XX) (πv : Xv ⟶ XX),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup πf Jf → (∀ x : Xf, πf x ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p → IsRegularLocalRing (Xf.presheaf.stalk x)) →
    (Jf.support : Set XX) ⊆ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).comap q).support \ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p → IsNowhereDense (Jf.support : Set XX) →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup πv Jv → (∀ x : Xv, πv x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p → IsRegularLocalRing (Xv.presheaf.stalk x)) →
    (Jv.support : Set XX) ⊆ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).comap q).support ∩ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p → IsNowhereDense (Jv.support : Set XX) →
    ∃ (Xp : Scheme.{u}) (π₂ : Xp ⟶ XX),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π₂ (Jf * Jv) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.IsRegularScheme Xp ∧ ((Jf * Jv).support : Set XX) ⊆ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).comap q).support ∧
      IsNowhereDense ((Jf * Jv).support : Set XX) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).comap q).comap π₂)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.EtaleLocalInvariantMul : Prop :=
  ∀ (j : ℕ) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (w : W.X) (XX : Scheme.{u}) (q : XX ⟶ (R.T W).Y j)
    (J₁ J₂ : XX.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsEtaleLocalInvariant R W w q J₁ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsEtaleLocalInvariant R W w q J₂ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsEtaleLocalInvariant R W w q (J₁ * J₂)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsTowerPullback {X X' : Scheme.{u}} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerOfBlowups X) (T' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerOfBlowups X') (f : X' ⟶ X) : Prop :=
  ∃ g : ∀ i, T'.Y i ⟶ T.Y i, ∀ i, IsPullback (g i) (T'.p i) (T.p i) f ∧
    T'.π i ≫ g i = g (i + 1) ≫ T.π i ∧ T'.c i = (T.c i).comap (g i)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.towerIdeal {X : Scheme.{u}} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerOfBlowups X) (d : ℕ → ℕ) : ℕ → X.IdealSheafData
  | 0 => ⊤
  | i + 1 => Scheme.Hom.ker ((((towerIdeal T d i).comap (T.p i)) ^ d i * T.c i).subschemeι ≫ T.p i)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.TowerIdealFlatBaseChange : Prop :=
  ∀ (X X' : Scheme.{u}) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerOfBlowups X) (T' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerOfBlowups X') (f : X' ⟶ X), Flat f → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsTowerPullback T T' f →
    (∀ i, QuasiCompact (T.p i)) → ∀ (d : ℕ → ℕ) (n : ℕ), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.towerIdeal T' d n = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.towerIdeal T d n).comap f

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.HorizontalAndVerticalParts
