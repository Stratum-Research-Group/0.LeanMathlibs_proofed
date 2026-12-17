import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.SingularLocusAndCenters
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

section

section

variable {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.localizationToStage (Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (y : Y.X) : R.localScheme Y y ⟶ (R.T Y).Y j := pullback.fst _ _

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularClosure (Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : Closeds Y.X := ⟨closure (R.singularImage Y), isClosed_closure⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal (Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : ((R.T Y).Y j).IdealSheafData :=
  (Scheme.IdealSheafData.vanishingIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularClosure R Y)).comap ((R.T Y).p j)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsEtaleInvariantAtStage (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (w : W.X) (K : ((R.T W).Y j).IdealSheafData) : Prop :=
  R.IsLocalEtaleInvariant W w (K.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.localizationToStage R W w))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsShrunkNeighborhood (p : ℕ) (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (w : W.X) : Prop :=
  IsAffine W.X ∧ R.IsGenericSingular W w ∧ (∀ x ∈ R.singularImage W, w ⤳ x) ∧ CharP (W.X.residueField w) p

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IdealEqOn {X : Scheme.{u}} (I J : X.IdealSheafData) (O : X.Opens) : Prop :=
  ∀ U : X.affineOpens, U.1 ≤ O → I.ideal U = J.ideal U

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsCanonicalNormalizedBlowup (p : ℕ) (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) {XX : Scheme.{u}} (q : XX ⟶ (R.T W).Y j) : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup q (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W) ∧ IsProper q ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).comap q) ∧
    (∀ U : XX.affineOpens, ((p : ℕ) : Γ(XX, U.1)) ∈ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).comap q).ideal U) ∧
    (∀ x : XX, x ∉ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).comap q).support → IsRegularLocalRing (XX.presheaf.stalk x))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsEtaleLocalInvariant (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (w : W.X) {XX : Scheme.{u}} (q : XX ⟶ (R.T W).Y j) (Jx : XX.IdealSheafData) :
    Prop :=
  ∀ (Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (y : Y.X), R.IsGenericSingular Y y → ∀ (a b : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y W), Etale a.f → Etale b.f →
    a.f y = w → b.f y = w →
    ∀ θ : pullback q (R.map a j) ⟶ pullback q (R.map b j), θ ≫ pullback.snd _ _ = pullback.snd _ _ → IsIso θ →
      ∃ O : Y.X.Opens, y ∈ O ∧
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IdealEqOn (Jx.comap (pullback.fst q (R.map a j))) ((Jx.comap (pullback.fst q (R.map b j))).comap θ)
          ((pullback.snd q (R.map a j) ≫ (R.T Y).p j) ⁻¹ᵁ O)

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.SingularLocusAndCenters
