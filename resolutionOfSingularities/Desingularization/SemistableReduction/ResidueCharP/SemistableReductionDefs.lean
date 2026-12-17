import Mathlib
import Desingularization.SemistableReduction.StrictSemistability.StrictlySemistableModels
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.SemistableReduction.LevelIdeals

def SemistableReductionOfResidueCharP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O],
    (p : O) ∈ IsLocalRing.maximalIdeal O → Desingularization.SemistableReduction.KnudsenMumfordWaterman.HasSemistableReduction O

def SemistableReductionMixedCharacteristic : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O],
    (p : O) ∈ IsLocalRing.maximalIdeal O → Desingularization.SemistableReduction.KnudsenMumfordWaterman.HasSemistableReduction O

def SemistableReductionOfAlgClosedResidueField : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O],
    (p : O) ∈ IsLocalRing.maximalIdeal O → IsAlgClosed (IsLocalRing.ResidueField O) → Desingularization.SemistableReduction.KnudsenMumfordWaterman.HasSemistableReduction O

def IsLocallyEtaleOverStandardSemistableModel (O' : Type u) [CommRing O'] {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of O')) : Prop :=
  ∀ w : W, ∃ (V : W.Opens) (r s : ℕ) (ϖ : O')
    (h : (V : Scheme.{u}) ⟶ Spec (CommRingCat.of (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing O' r 0 s ϖ))),
    w ∈ V ∧ Irreducible ϖ ∧ Etale h ∧
    h ≫ Spec.map (CommRingCat.ofHom (algebraMap O' (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing O' r 0 s ϖ))) = V.ι ≫ g

def SemistableReductionEtaleLocallyStandard (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] : Prop :=
  ∀ (X₀ : Scheme.{u}) (f : X₀ ⟶ Spec (CommRingCat.of O))
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [Flat f],
    Smooth (Limits.pullback.snd f
      (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))))) →
    ∃ (E' : Type u) (_ : Field E') (_ : Algebra O E') (_ : Algebra (FractionRing O) E')
      (_ : IsScalarTower O (FractionRing O) E') (_ : FiniteDimensional (FractionRing O) E')
      (M : Ideal (integralClosure O E')) (_ : M.IsMaximal)
      (_ : IsDiscreteValuationRing (Localization.AtPrime M))
      (a : (Limits.pullback f (Spec.map (CommRingCat.ofHom
        (algebraMap O (Localization.AtPrime M))))).IdealSheafData)
      (W : Scheme.{u})
      (π : W ⟶ Limits.pullback f (Spec.map (CommRingCat.ofHom
        (algebraMap O (Localization.AtPrime M)))))
      (U : (Limits.pullback f (Spec.map (CommRingCat.ofHom
        (algebraMap O (Localization.AtPrime M))))).Opens),
      (∀ x, x ∈ U ↔ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom
        (algebraMap O (Localization.AtPrime M)))) x ≠
          IsLocalRing.closedPoint (Localization.AtPrime M)) ∧
      Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π a ∧ (∀ x ∈ a.support, x ∉ U) ∧ IsProper π ∧ IsIso (π ∣_ U) ∧
      Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsStrictlySemistable (π ≫ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom
        (algebraMap O (Localization.AtPrime M))))) ∧
      IsLocallyEtaleOverStandardSemistableModel (Localization.AtPrime M) (π ≫ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom
        (algebraMap O (Localization.AtPrime M)))))

def SemistableReductionEtaleLocallyStandardOfResidueCharP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O],
    (p : O) ∈ IsLocalRing.maximalIdeal O → SemistableReductionEtaleLocallyStandard O

def ResolutionResidueCharPImpliesSemistableReduction : Prop := Desingularization.SemistableReduction.ValuedFunctionFields.LocalUniformizationMonomialDenominatorsResidueChar.{u} → Desingularization.SemistableReduction.KnudsenMumfordWaterman.KnudsenMumfordWaterman → SemistableReductionOfResidueCharP.{u}

def ResolutionResidueCharPImpliesEtaleLocallyStandardReduction : Prop := Desingularization.SemistableReduction.ValuedFunctionFields.LocalUniformizationMonomialDenominatorsResidueChar.{u} → Desingularization.SemistableReduction.KnudsenMumfordWaterman.KnudsenMumfordWaterman → SemistableReductionEtaleLocallyStandardOfResidueCharP.{u}

end Desingularization.SemistableReduction.LevelIdeals
