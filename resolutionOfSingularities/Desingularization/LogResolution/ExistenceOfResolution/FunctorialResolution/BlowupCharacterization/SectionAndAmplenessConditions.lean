import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleBlowups.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.SectionAndAmplenessConditions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.ProperBirationalOverNormalHasBijectiveSections : Prop :=
  ∀ (X Y : Scheme.{u}) [IsNoetherian X] (φ : Y ⟶ X) [IsProper φ],
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme X → IsReduced Y →
    (∃ U : X.Opens, Dense (U : Set X) ∧ IsIso (φ ∣_ U) ∧ Dense ((φ ⁻¹ᵁ U : Y.Opens) : Set Y)) →
    ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ Function.Bijective (φ.app U.1)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.ProperAmpleWithBijectiveSectionsIsBlowup : Prop :=
  ∀ (W : Scheme.{u}) (A : CommRingCat.{u}) [IsNoetherianRing A] (ρ : W ⟶ Spec A) [IsProper ρ]
    (L : W.IdealSheafData),
    Function.Surjective ρ.base → Function.Bijective ρ.appTop → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor L →
    (∀ w : W, ∃ m : ℕ, 1 ≤ m ∧ ∃ s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (L ^ m) ⊤,
        w ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ m) ⊤ s ∧ IsAffineOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ m) ⊤ s)) →
    ∃ n : ℕ, 1 ≤ n ∧ ∀ k : ℕ, 1 ≤ k → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong ρ ((L ^ (n * k)).map ρ)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.AmpleOverPullsBackToAffine : Prop :=
  ∀ (X Y : Scheme.{u}) (φ : Y ⟶ X) (L : Y.IdealSheafData) (U : X.Opens) (hU : IsAffineOpen U),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.IsRelativelyAmple φ L → ∀ w : (pullback φ hU.fromSpec : Scheme.{u}), ∃ m : ℕ, 1 ≤ m ∧
      ∃ s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections ((L.comap (pullback.fst φ hU.fromSpec)) ^ m) ⊤,
        w ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus ((L.comap (pullback.fst φ hU.fromSpec)) ^ m) ⊤ s ∧
          IsAffineOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus ((L.comap (pullback.fst φ hU.fromSpec)) ^ m) ⊤ s)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealSheafMapCommutesWithOpenBaseChange : Prop :=
  ∀ (X Y V : Scheme.{u}) (φ : Y ⟶ X) [QuasiCompact φ] (g : V ⟶ X) [IsOpenImmersion g] (I : Y.IdealSheafData),
    (I.map φ).comap g = (I.comap (pullback.fst φ g)).map (pullback.snd φ g)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.SectionAndAmplenessConditions
