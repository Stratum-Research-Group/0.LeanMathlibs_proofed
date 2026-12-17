import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.AffineBlowupChartPreimages
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.SectionAndAmplenessConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.AffineBlowupChartCoverIsBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.Defs
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.IdealIsPrincipalOnNonvanishingLocus : Prop :=
  ∀ (W : Scheme.{u}) (I : W.IdealSheafData) (V : W.Opens) (s : Γ(W, V)), s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections I V →
    ∀ (O : W.affineOpens) (hV : O.1 ≤ V), O.1 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus I V s →
      I.ideal O = Ideal.span {W.presheaf.map (homOfLE hV).op s}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.NonvanishingLocusOfPow : Prop :=
  ∀ (W : Scheme.{u}) (L : W.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor L →
    ∀ (V : W.Opens) (n k : ℕ) (s : Γ(W, V)), 1 ≤ n → 1 ≤ k → s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (L ^ n) V →
      s ^ k ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (L ^ (n * k)) V ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ (n * k)) V (s ^ k) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ n) V s

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PowerKillsSectionZeroOnNonvanishingLocus : Prop :=
  ∀ (W : Scheme.{u}) (L : W.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor L →
    ∀ (n : ℕ) (V : W.Opens), 1 ≤ n → IsCompact (V : Set W) → ∀ (s r : Γ(W, V)), s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (L ^ n) V →
      ∀ hle : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ n) V s ≤ V, W.presheaf.map (homOfLE hle).op r = 0 → ∃ e : ℕ, s ^ e * r = 0

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.SectionsOnNonvanishingLocusExtend : Prop :=
  ∀ (W : Scheme.{u}) [CompactSpace W] [QuasiSeparatedSpace W] (L : W.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor L →
    ∀ (n : ℕ), 1 ≤ n → ∀ s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (L ^ n) ⊤, ∀ c : Γ(W, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus (L ^ n) ⊤ s),
      ∃ k : ℕ, ∃ t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections (L ^ (n * k)) ⊤,
        W.presheaf.map (homOfLE le_top).op t = W.presheaf.map (homOfLE le_top).op (s ^ k) * c

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.SubschemeRestrictionKernelEqIdealSections : Prop :=
  ∀ (W : Scheme.{u}) (I : W.IdealSheafData) (V : W.Opens) (f : Γ(W, V)),
    (I.subschemeι.app V).hom f = 0 ↔ f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections I V

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalChartCriterionForBlowup : Prop :=
  ∀ (X : Scheme.{u}) (R : Type u) [CommRing R] [IsNoetherianRing R] (ρ : X ⟶ Spec (CommRingCat.of R))
    [UniversallyClosed ρ] (ι : Type u) (s : Finset ι) (g : ι → R) (J : Ideal R) (O : ι → X.Opens),
    Function.Surjective ρ.base →
    (∀ a ∈ s, g a ∈ J) →
    (∀ a ∈ s, IsAffineOpen (O a)) →
    (∀ x : X, ∃ a ∈ s, x ∈ O a) →
    (∀ a ∈ s, _root_.Desingularization.Blowup.sectionsRingHom ρ (O a) (g a) ∈ nonZeroDivisors Γ(X, O a)) →
    (∀ a ∈ s, ∀ b ∈ s, ∃ t, _root_.Desingularization.Blowup.sectionsRingHom ρ (O a) (g a) * t = _root_.Desingularization.Blowup.sectionsRingHom ρ (O a) (g b)) →
    (∀ a ∈ s, ∀ j ∈ J, ∃ c, _root_.Desingularization.Blowup.sectionsRingHom ρ (O a) (g a) * c = _root_.Desingularization.Blowup.sectionsRingHom ρ (O a) j) →
    (∀ a ∈ s, ∀ c : Γ(X, O a), c ∈ Subring.closure (Set.range (_root_.Desingularization.Blowup.sectionsRingHom ρ (O a)) ∪
        {c' | ∃ j ∈ J, _root_.Desingularization.Blowup.sectionsRingHom ρ (O a) (g a) * c' = _root_.Desingularization.Blowup.sectionsRingHom ρ (O a) j})) →
    (∀ a ∈ s, ∀ r : R, _root_.Desingularization.Blowup.sectionsRingHom ρ (O a) r = 0 → ∃ m : ℕ, g a ^ m * r = 0) →
    (∀ a ∈ s, ∀ b ∈ s, ∀ t : Γ(X, O b),
      _root_.Desingularization.Blowup.sectionsRingHom ρ (O b) (g b) * t = _root_.Desingularization.Blowup.sectionsRingHom ρ (O b) (g a) → X.basicOpen t ≤ O a) →
    _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ (_root_.Desingularization.Blowup.specIdealSheaf J)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.SectionIsNonZeroDivisorOnNonvanishingLocus : Prop :=
  ∀ (W : Scheme.{u}) (I : W.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor I → ∀ (V : W.Opens) (s : Γ(W, V)), s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.idealSections I V →
    ∀ (O : W.affineOpens) (hV : O.1 ≤ V), O.1 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.nonVanishingLocus I V s →
      W.presheaf.map (homOfLE hV).op s ∈ nonZeroDivisors Γ(W, O.1)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.PowIsEffectiveCartier : Prop :=
  ∀ (W : Scheme.{u}) (L : W.IdealSheafData), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor L → ∀ n : ℕ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (L ^ n)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.Defs
