import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.FlatOverBase
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
open AlgebraicGeometry CategoryTheory

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections {Y : Scheme.{u}} (I : Y.IdealSheafData) (V : Y.Opens) : Set Γ(Y, V) :=
  {s | ∀ (W : Y.affineOpens) (h : W.1 ≤ V), Y.presheaf.map (homOfLE h).op s ∈ I.ideal W}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus {Y : Scheme.{u}} (I : Y.IdealSheafData) (V : Y.Opens) (s : Γ(Y, V)) : Y.Opens :=
  ⨆ (W : Y.affineOpens) (h : W.1 ≤ V) (_ : I.ideal W = Ideal.span {Y.presheaf.map (homOfLE h).op s}), W.1

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.IsRelativelyAmple {X Y : Scheme.{u}} (f : Y ⟶ X) (L : Y.IdealSheafData) : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor L ∧ QuasiCompact f ∧
    ∀ (U : X.affineOpens) (O : Y.Opens) (y : Y), y ∈ O → O ≤ f ⁻¹ᵁ U.1 →
      ∃ n : ℕ, 1 ≤ n ∧ ∃ s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (L ^ n) (f ⁻¹ᵁ U.1),
        y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ n) (f ⁻¹ᵁ U.1) s ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ n) (f ⁻¹ᵁ U.1) s ≤ O ∧
          IsAffineOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ n) (f ⁻¹ᵁ U.1) s)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.DescentLineBundleRelativelyAmple (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr → ∀ (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsAdmissibleConstantsViaJets Tr κ E →
    ∀ D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.IsDescentModel Tr κ E D →
      ∃ (E1 E2 : ℕ → ℕ), (∀ j, 1 ≤ E1 j) ∧ (∀ j, 1 ≤ E2 j) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.IsRelativelyAmple D.φ (D.centerIdealProduct ⟨E1, E2, 0, 0⟩)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.ComparisonMapBirational (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr → ∀ (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsAdmissibleConstantsViaJets Tr κ E →
    ∀ D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.IsDescentModel Tr κ E D →
      ∃ U : D.Nu.Opens, Dense (U : Set D.Nu) ∧ IsIso (D.φ ∣_ U) ∧
        Dense ((D.φ ⁻¹ᵁ U : D.U.Ifff.subscheme.Opens) : Set D.U.Ifff.subscheme)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
