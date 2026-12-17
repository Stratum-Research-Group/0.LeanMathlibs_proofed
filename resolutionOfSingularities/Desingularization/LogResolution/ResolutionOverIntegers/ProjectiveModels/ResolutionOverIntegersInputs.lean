import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.BlowupGenericFiber
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionOfSingularities
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution

def IsProperBirational {W X : Scheme.{u}} (π : W ⟶ X) : Prop :=
  IsProper π ∧ ∃ U : X.Opens, (U : Set X).Nonempty ∧ IsIso (π ∣_ U)

def ProperBirationalComp : Prop :=
  ∀ {X₀ X₁ X₂ : Scheme.{u}} (π₀ : X₁ ⟶ X₀) (π₁ : X₂ ⟶ X₁), IrreducibleSpace X₁ →
    IsProperBirational π₀ → IsProperBirational π₁ → IsProperBirational (π₁ ≫ π₀)

def BlowupIntegralProperBirational : Prop :=
  ∀ {X X' : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (b : X' ⟶ X)
    (J : X.IdealSheafData), Desingularization.Blowup.IsBlowupAlongIdealSheaf b J → J ≠ ⊥ →
      IsIntegral X' ∧ IsLocallyNoetherian X' ∧ IsProperBirational b

def ProjOverIsProper : Prop :=
  ∀ {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)),
    IsProjectiveOver f → IsProper f

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution
