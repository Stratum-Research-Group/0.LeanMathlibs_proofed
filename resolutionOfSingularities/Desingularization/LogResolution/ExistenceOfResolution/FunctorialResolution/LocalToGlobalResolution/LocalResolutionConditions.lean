import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionOfSingularities
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.LocalResolutionConditions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.HasLocalResolutionAt {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X) : Prop :=
  ∃ (K : (R.localScheme V ξ).IdealSheafData) (Xp : Scheme.{u}) (π : Xp ⟶ R.localScheme V ξ), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π K ∧
    (∀ x : Xp, IsRegularLocalRing (Xp.presheaf.stalk x)) ∧
    ((K.support : Set (R.localScheme V ξ)) ⊆
      R.localSchemeToSpecStalk V ξ ⁻¹' {IsLocalRing.closedPoint (V.X.presheaf.stalk ξ)}) ∧
    (∀ x : R.localScheme V ξ, x ∉ K.support → IsRegularLocalRing ((R.localScheme V ξ).presheaf.stalk x)) ∧
    R.IsLocalInvariant V ξ K

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.LocalResolutionAtCharZeroPoints : Prop :=
  ∀ (j : ℕ) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X), R.IsGenericSingular V ξ →
    CharZero (V.X.residueField ξ) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.HasLocalResolutionAt R V ξ

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.ExistsFunctorialLocalSequences : Prop :=
  ∀ (j : ℕ) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j), ∃ S : ∀ (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X), _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups (R.localScheme V ξ),
    ∀ (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X), R.IsGenericSingular V ξ → CharZero (V.X.residueField ξ) →
      IsNoetherian (R.localScheme V ξ) ∧ IsReduced (R.localScheme V ξ) ∧
      IsNowhereDense (R.localSchemeToSpecStalk V ξ ⁻¹' {IsLocalRing.closedPoint (V.X.presheaf.stalk ξ)}) ∧
      (∀ x : (S V ξ).lastObj, IsRegularLocalRing ((S V ξ).lastObj.presheaf.stalk x)) ∧
      (S V ξ).CentersLieOver (R.localSchemeToSpecStalk V ξ ⁻¹' {IsLocalRing.closedPoint (V.X.presheaf.stalk ξ)}) ∧
      (∀ i < (S V ξ).length, IsNowhereDense (((S V ξ).center i).support : Set ((S V ξ).schemeAt i))) ∧
      ∀ (Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (y : Y.X), R.IsGenericSingular Y y → ∀ (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y V) (ha : a.f y = ξ),
        Flat (R.localSchemeMapOfEq a y ξ ha) ∧ _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence (R.localSchemeMapOfEq a y ξ ha) (S Y y) (S V ξ) ∧
        ∀ i < (S V ξ).length, ∃ x, x ∈ (((S V ξ).center i).comap
          (pullback.snd (R.localSchemeMapOfEq a y ξ ha) ((S V ξ).projectionToBase i))).support

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.LocalResolutionConditions
