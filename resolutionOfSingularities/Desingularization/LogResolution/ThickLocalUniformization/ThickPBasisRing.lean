import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation
import Desingularization.HenselianFunctions.HenselianFunction
open scoped NNReal
open MvPolynomial Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization

structure IsThickPBasisRing (p : ℕ) {K : Type u} [Field K] (v : Valuation K ℝ≥0) (R : Subring K) {D : ℕ} (t : Fin D → K) : Prop where
  thick : IsThick p v
  pb : IsPBasis p t
  span : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PSpansWithin p (R : Set K) t
  mem : ∀ i, t i ∈ R
  le : R ≤ v.integer
  noeth : IsNoetherianRing R

def IsGaussWithRadii {R F : Type u} [CommRing R] [NormedField F] {e : ℕ} (Q : R →+* F) (s : Fin e → F) (r : Fin e → ℝ) : Prop :=
  ∀ (q : MvPolynomial (Fin e) R) (d : Fin e →₀ ℕ), ‖Q (q.coeff d)‖ * ∏ i, r i ^ d i ≤ ‖Desingularization.HenselianFunctions.evalPoint Q s q‖

def CompletionExtensionInjective : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K F : Type u) [Field K] [CharP K p] [NormedField F] [IsUltrametricDist F]
    (v : Valuation K ℝ≥0) (R : Subring K) (D : ℕ) (t : Fin D → K), IsThickPBasisRing p v R t →
    ∀ P : K →+* F, (∀ f, ‖P f‖₊ = v f) →
    (∀ (m : Ideal R), (∀ r, r ∈ m ↔ v (r : K) < 1) → ∀ π', IsCompletionExtension m (P.comp R.subtype) π' → Function.Injective π') ∧
    ∀ (e : ℕ) (s : Fin e → F) (r : Fin e → ℝ), (∀ i, 0 < r i) → IsGaussWithRadii (P.comp R.subtype) s r →
      ∀ π', IsCompletionExtension (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) (Desingularization.HenselianFunctions.evalPoint (P.comp R.subtype) s) π' → Function.Injective π'

def HenselFunctionIdentityPrinciple : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ K F : Type u) [Field κ] [Field K] [CharP K p] [NormedField F] [IsUltrametricDist F]
    [CompleteSpace F] [IsAlgClosed F] (v : Valuation K ℝ≥0) (R : Subring K) [Algebra κ R] (D : ℕ) (t : Fin D → K),
    IsThickPBasisRing p v R t → ∀ P : K →+* F, (∀ f, ‖P f‖₊ = v f) →
    (∀ (m : Ideal R), (∀ r, r ∈ m ↔ v (r : K) < 1) → ∀ f : (R →+* F) → F, IsHenselFunction κ m f → f (P.comp R.subtype) = 0 →
      ∀ π, IsAdmissible m π → f π = 0) ∧
    (∀ (e : ℕ) (s : Fin e → F) (r : Fin e → ℝ), (∀ i, 0 < r i) → (∀ i, ‖s i‖ ≤ 1) → IsGaussWithRadii (P.comp R.subtype) s r →
      ∀ f : (MvPolynomial (Fin e) R →+* F) → F, IsHenselFunction κ (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) f →
        f (Desingularization.HenselianFunctions.evalPoint (P.comp R.subtype) s) = 0 → ∀ π, IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) π → f π = 0) ∧
    ∀ (e : ℕ) (s₀ : Fin e → F) (ν : K), ν ≠ 0 → v ν ≤ 1 → Desingularization.HenselianFunctions.IsGaussPoint (P.comp v.integer.subtype) s₀ →
      ∀ f : (MvPolynomial (Fin e) R →+* F) → F, IsHenselFunction κ (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) f →
        f (Desingularization.HenselianFunctions.evalPoint (P.comp R.subtype) fun i => P ν * s₀ i) = 0 → ∀ π, IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) π → f π = 0

end Desingularization.LogResolution.ThickLocalUniformization
