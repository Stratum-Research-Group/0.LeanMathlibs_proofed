import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.AmplenessConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.Definitions
open AlgebraicGeometry CategoryTheory

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.GeneratorLocusMul : Prop :=
  ∀ (W : Scheme.{u}) (I J : W.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor I → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor J →
    ∀ (V : W.Opens) (a b : Γ(W, V)), a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections I V → b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections J V →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (I * J) V (a * b) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus I V a ⊓ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus J V b

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.GeneratorLocusRestrict : Prop :=
  ∀ (W : Scheme.{u}) (I : W.IdealSheafData) (V V' : W.Opens) (h : V' ≤ V) (s : Γ(W, V)),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus I V' (W.presheaf.map (homOfLE h).op s) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus I V s ⊓ V'

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.GeneratorLocusOneEqBasicOpen : Prop :=
  ∀ (W : Scheme.{u}) (V : W.Opens) (c : Γ(W, V)), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (1 : W.IdealSheafData) V c = W.basicOpen c

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.GeneratorLocusComap : Prop :=
  ∀ (X Y : Scheme.{u}) (f : Y ⟶ X) (I : X.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor I → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (I.comap f) →
    ∀ (V : X.Opens) (V' : Y.Opens) (e : V' ≤ f ⁻¹ᵁ V) (s : Γ(X, V)), s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections I V →
      f.appLE V V' e s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (I.comap f) V' ∧
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (I.comap f) V' (f.appLE V V' e s) = V' ⊓ f ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus I V s

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.SectionExtensionFromGeneratorLocus : Prop :=
  ∀ (W : Scheme.{u}) (V : W.Opens), IsCompact (V : Set W) → IsQuasiSeparated (V : Set W) →
    ∀ (H J : W.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor H → ∀ (k : ℕ) (τ : Γ(W, V)), 1 ≤ k → τ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (H ^ k) V →
      ∀ (D : W.Opens) (hD : D ≤ V), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (H ^ k) V τ = D → ∀ c ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections J D,
        ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → ∃ T ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (J * H ^ (k * q)) V,
          W.presheaf.map (homOfLE hD).op T = W.presheaf.map (homOfLE hD).op τ ^ q * c

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.AffineGeneratorLociFormBasis : Prop :=
  ∀ (W : Scheme.{u}) (G : W.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor G → ∀ (V : W.Opens), IsCompact (V : Set W) →
    IsQuasiSeparated (V : Set W) →
    (∀ w ∈ V, ∃ N : ℕ, 1 ≤ N ∧ ∃ σ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (G ^ N) V,
      w ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (G ^ N) V σ ∧ IsAffineOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (G ^ N) V σ)) →
    ∀ (O : W.Opens) (w : W), w ∈ O → O ≤ V → ∃ N : ℕ, 1 ≤ N ∧ ∃ σ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (G ^ N) V,
      w ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (G ^ N) V σ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (G ^ N) V σ ≤ O ∧ IsAffineOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (G ^ N) V σ)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.QuasiSeparatedOfAmpleOver : Prop :=
  ∀ (X Y : Scheme.{u}) (φ : Y ⟶ X) (L : Y.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.IsRelativelyAmple φ L → QuasiSeparated φ

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleOverComposition.Definitions
