import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.FlatOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.BlowupConditions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.NormalizedBlowupThenBlowupIsBlowup : Prop :=
  ∀ (X Y₁ Y : Scheme.{u}) [IsNoetherian X] (π₁ : Y₁ ⟶ X) (π : Y ⟶ Y₁) (I : X.IdealSheafData)
    (J : Y₁.IdealSheafData) (Z : Set X), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme X → IsClosed Z → IsNowhereDense Z →
    (I.support : Set X) ⊆ Z → (J.support : Set Y₁) ⊆ {y | π₁ y ∈ Z} → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π₁ I → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π J → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme Y →
    ∃ M k : ℕ,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (π ≫ π₁) ((((I.comap (π ≫ π₁)) ^ M * J.comap π) ^ k).map (π ≫ π₁))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.DescentIdealSupportInZeroLocus (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr → ∀ (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsDescentDatum Tr κ δ E D →
      ((D.weightZeroIdeal δ).support : Set E.EE) ⊆ E.EE.zeroLocus (U := ⊤) {E.T}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.ZeroLocusNowhereDenseInCenter (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p, IsNowhereDense {z : E.I.subscheme | E.I.subschemeι z ∈ E.EE.zeroLocus (U := ⊤) {E.T}}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.NormalizationIsoOfNormalizedBlowup : Prop :=
  ∀ (S W : Scheme.{u}) [IsNoetherian S] (π : W ⟶ S) [QuasiCompact π] [QuasiSeparated π] (K : S.IdealSheafData),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme S → IsNowhereDense (K.support : Set S) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π K → IsIso π.fromNormalization

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.NormalizationIdealPowerEqIntegralClosure : Prop :=
  ∀ (S W : Scheme.{u}) [IsNoetherian S] [IsReduced S] (π : W ⟶ S) [QuasiCompact π] [QuasiSeparated π]
    (K : S.IdealSheafData), IsNowhereDense (K.support : Set S) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π K →
      ∀ (d : ℕ) (V : π.normalization.affineOpens),
        ((((K.comap π) ^ d).map π.toNormalization).ideal V : Set Γ(π.normalization, V.1)) =
          _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.idealIntegralClosure ((K.comap π.fromNormalization).ideal V ^ d)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.PreimageNowhereDenseUnderNormalizedBlowup : Prop :=
  ∀ (X Y₁ : Scheme.{u}) [IsNoetherian X] (π₁ : Y₁ ⟶ X) (I : X.IdealSheafData) (Z : Set X),
    IsReduced X → IsClosed Z → IsNowhereDense Z → (I.support : Set X) ⊆ Z → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π₁ I →
      IsNowhereDense {y : Y₁ | π₁ y ∈ Z}

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.BlowupConditions
