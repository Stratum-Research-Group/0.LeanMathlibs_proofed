import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.LocalResolutionConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionOfSingularities
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.SequenceConditions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.LocalSchemeProperties : Prop :=
  ∀ (j : ℕ) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X), R.IsGenericSingular V ξ →
    CharZero (V.X.residueField ξ) →
      IsNoetherian (R.localScheme V ξ) ∧ IsReduced (R.localScheme V ξ) ∧
      IsNowhereDense (R.localSchemeToSpecStalk V ξ ⁻¹' {IsLocalRing.closedPoint (V.X.presheaf.stalk ξ)}) ∧
      ∀ (Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (y : Y.X), R.IsGenericSingular Y y → ∀ (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y V) (ha : a.f y = ξ),
        Flat (R.localSchemeMapOfEq a y ξ ha) ∧ Surjective (R.localSchemeMapOfEq a y ξ ha)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.ExistsCompatibleLocalSequences : Prop :=
  ∀ (j : ℕ) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j), ∃ (Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u} → Scheme.{u}) (H : ∀ V, _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups (Q V))
    (ι : ∀ (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X), R.localScheme V ξ ⟶ Q V) (S : ∀ (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X), _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups (R.localScheme V ξ)),
    ∀ (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X), R.IsGenericSingular V ξ → CharZero (V.X.residueField ξ) →
      Flat (ι V ξ) ∧ IsPreimmersion (ι V ξ) ∧ _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence (ι V ξ) (S V ξ) (H V) ∧
      (∀ i ≤ (H V).length, IsLocallyNoetherian ((H V).schemeAt i)) ∧ (H V).CentersLieOver (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.nonRegularLocus (Q V)) ∧
      (∀ i < (H V).length, IsNowhereDense (((H V).center i).support : Set ((H V).schemeAt i))) ∧
      (∀ i < (S V ξ).length, ∃ x, x ∈ ((S V ξ).center i).support) ∧
      (∀ x : (S V ξ).lastObj, IsRegularLocalRing ((S V ξ).lastObj.presheaf.stalk x)) ∧
      ∀ (Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (y : Y.X), R.IsGenericSingular Y y → ∀ (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y V) (ha : a.f y = ξ),
        _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence (R.localSchemeMapOfEq a y ξ ha) (S Y y) (S V ξ)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.CentersOverNonRegularOfFlatPreimmersion : Prop :=
  ∀ {X X' : Scheme.{u}} (ι : X' ⟶ X) [Flat ι] [IsPreimmersion ι] (s' : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X')
    (s : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X), _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence ι s' s → (∀ i ≤ s.length, IsLocallyNoetherian (s.schemeAt i)) →
    s.CentersLieOver (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.nonRegularLocus X) →
    (∀ i < s.length, IsNowhereDense ((s.center i).support : Set (s.schemeAt i))) →
    s'.CentersLieOver (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.nonRegularLocus X') ∧
      ∀ i < s'.length, IsNowhereDense ((s'.center i).support : Set (s'.schemeAt i))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.NonRegularLocusInClosedFiber : Prop :=
  ∀ (j : ℕ) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X), R.IsGenericSingular V ξ →
    CharZero (V.X.residueField ξ) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.nonRegularLocus (R.localScheme V ξ) ⊆ R.localSchemeToSpecStalk V ξ ⁻¹' {IsLocalRing.closedPoint (V.X.presheaf.stalk ξ)}

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.SequenceConditions
