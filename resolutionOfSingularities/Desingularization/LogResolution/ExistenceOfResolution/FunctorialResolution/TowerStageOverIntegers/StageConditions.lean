import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.SingularLocusAndCenters
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.StageConditions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.ShrunkNeighborhoodExists (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (j : ℕ) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X), R.IsGenericSingular V ξ → CharP (V.X.residueField ξ) p →
    ∃ (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) (w : W.X), a.f w = ξ ∧ IsOpenImmersion a.f ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsShrunkNeighborhood R p W w

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.StageNormalAwayFromSingularLocus : Prop :=
  ∀ (j : ℕ) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (w : W.X), R.IsGenericSingular W w →
    IsNoetherian ((R.T W).Y j) ∧ IsClosed (R.singularImage W) ∧
    IsNowhereDense ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).support : Set ((R.T W).Y j)) ∧
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).support : Set ((R.T W).Y j)) ⊆ (R.T W).p j ⁻¹' R.singularImage W ∧
    (∀ x : (R.T W).Y j, x ∉ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).support →
      IsDomain (((R.T W).Y j).presheaf.stalk x) ∧ IsIntegrallyClosed (((R.T W).Y j).presheaf.stalk x))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.SingularLocusIdealComap : Prop :=
  ∀ (j : ℕ) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (W Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y W), (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).comap (R.map a j) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R Y

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.CanonicalNormalizedBlowupExists (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (j : ℕ) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (w : W.X), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsShrunkNeighborhood R p W w →
    ∃ (XX : Scheme.{u}) (q : XX ⟶ (R.T W).Y j), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsCanonicalNormalizedBlowup R p W q

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.PushforwardIdealEtaleInvariant (p : ℕ) [Fact p.Prime] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.SingularLocusIdealComap.{u} →
  ∀ (j : ℕ) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (w : W.X), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsShrunkNeighborhood R p W w →
  ∀ (XX : Scheme.{u}) (q : XX ⟶ (R.T W).Y j), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsCanonicalNormalizedBlowup R p W q →
  ∀ Jx : XX.IdealSheafData, (Jx.support : Set XX) ⊆ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).comap q).support → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsEtaleLocalInvariant R W w q Jx →
  ∀ d : ℕ,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsEtaleInvariantAtStage R W w (Scheme.Hom.ker ((((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).comap q) ^ d * Jx).subschemeι ≫ q)) ∧
    ((Scheme.Hom.ker ((((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).comap q) ^ d * Jx).subschemeι ≫ q)).support : Set ((R.T W).Y j)) ⊆
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).support

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.ResolutionLocalizes : Prop :=
  ∀ (j : ℕ) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (w : W.X), R.IsGenericSingular W w → IsNoetherian ((R.T W).Y j) →
  ∀ (K I₀ : ((R.T W).Y j).IdealSheafData) (Xp : Scheme.{u}) (π : Xp ⟶ (R.T W).Y j),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π K → _root_.Desingularization.LogResolution.ExistenceOfResolution.IsRegularScheme Xp → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (I₀.comap π) →
    (∀ x : (R.T W).Y j, x ∉ I₀.support →
      IsDomain (((R.T W).Y j).presheaf.stalk x) ∧ IsIntegrallyClosed (((R.T W).Y j).presheaf.stalk x)) →
    (K.support : Set ((R.T W).Y j)) ⊆ I₀.support → (I₀.support : Set ((R.T W).Y j)) ⊆ (R.T W).p j ⁻¹' R.singularImage W →
    ∃ (Xp' : Scheme.{u}) (π' : Xp' ⟶ R.localScheme W w),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π' (K.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.localizationToStage R W w)) ∧ (∀ x : Xp', IsRegularLocalRing (Xp'.presheaf.stalk x)) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((I₀.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.localizationToStage R W w)).comap π') ∧
      (∀ x : R.localScheme W w, ¬ (IsDomain ((R.localScheme W w).presheaf.stalk x) ∧
        IsIntegrallyClosed ((R.localScheme W w).presheaf.stalk x)) → x ∈ (I₀.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.localizationToStage R W w)).support) ∧
      ((K.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.localizationToStage R W w)).support : Set (R.localScheme W w)) ⊆ (I₀.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.localizationToStage R W w)).support ∧
      ((I₀.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.localizationToStage R W w)).support : Set (R.localScheme W w)) ⊆
        R.localSchemeToSpecStalk W w ⁻¹' {IsLocalRing.closedPoint (W.X.presheaf.stalk w)}

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.StageConditions
