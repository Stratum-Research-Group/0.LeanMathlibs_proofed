import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimes
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ResolutionOverIntegersInputs
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimesSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.localizationAtPrime {X : Scheme.{u}} (s : X ⟶ Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}) (p : ℕ) [Fact p.Prime] : Scheme.{u} :=
  pullback s (Spec.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.intToLocalizationAtPrime.{u} p))

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime {X : Scheme.{u}} (s : X ⟶ Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}) (p : ℕ) [Fact p.Prime] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.localizationAtPrime s p ⟶ X :=
  pullback.fst s (Spec.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.intToLocalizationAtPrime.{u} p))

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.localizationAtPrimeToSpec {X : Scheme.{u}} (s : X ⟶ Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}) (p : ℕ) [Fact p.Prime] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.localizationAtPrime s p ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) :=
  pullback.snd s (Spec.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.intToLocalizationAtPrime.{u} p))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.IsNormalization {X' X : Scheme.{u}} (ν : X' ⟶ X) : Prop :=
  IsIntegral X' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.IsNormalScheme X' ∧ IsIntegralHom ν ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.IsBirational ν

def _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExists : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X] [QuasiSeparatedSpace X],
    (∃ U : X.Opens, (U : Set X).Nonempty ∧ ∀ x ∈ U, IsIntegrallyClosed (X.presheaf.stalk x)) →
    ∃ (X' : Scheme.{u}) (ν : X' ⟶ X), _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.IsNormalization ν

def _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationIsIsoOverNormalLocus : Prop :=
  ∀ {X' X : Scheme.{u}} [IsIntegral X] (ν : X' ⟶ X), _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.IsNormalization ν → ∀ U : X.Opens,
    (∀ x ∈ U, IsIntegrallyClosed (X.presheaf.stalk x)) → IsIso (ν ∣_ U)

end

end Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimesSupplement
