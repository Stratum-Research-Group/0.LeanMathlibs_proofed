import Desingularization.HenselianFunctions.HenselianFunction
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.RestrictedPowerSeriesExpansion
import Desingularization.LogResolution.ThickLocalUniformization.ThickPBasisRing
open MvPolynomial Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall

def IsFFiniteField (R : Type u) [CommRing R] : Prop :=
  IsField R ∧ (ringChar R).Prime ∧ ∃ s : Finset R, ∀ c : R, ∃ f : R → R, c = ∑ i ∈ s, f i ^ ringChar R * i

variable {A : Type u} [CommRing A] {F : Type u} [NormedField F]

def IsGround (g : Subring A) : Prop := IsFFiniteField g

open Classical in
def IsPresentedFunctionWithResidue (g : Subring A) (I : Ideal A) (f : (A →+* F) → F) (a₀ : A) : Prop :=
  if h : IsGround g then (letI : Field g := h.1.toField; Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.IsPresentedFunctionWithResidue g I f a₀) else Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I f a₀

def IsPresentedFunction (g : Subring A) (I : Ideal A) (f : (A →+* F) → F) : Prop := ∃ a₀, IsPresentedFunctionWithResidue g I f a₀

def groundIn {K : Type u} [Field K] (γ : Subfield K) (R : Subring K) : Subring R := γ.toSubring.comap R.subtype

noncomputable def groundPolynomial {K : Type u} [Field K] (γ : Subfield K) (R : Subring K) (e : ℕ) : Subring (MvPolynomial (Fin e) R) :=
  (groundIn γ R).map C

def groundSubalgebra {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] (κ : Subfield Ω) (B : Subalgebra k Ω) : Subring B :=
  κ.toSubring.comap (B.val : B →+* Ω)

def IsFFiniteSubfield {K : Type u} [Field K] (γ : Subfield K) : Prop := IsFFiniteField γ

section
variable (A) (g : Subring A) (I : Ideal A) (F)

def PresentedFunctionRingOps : Prop :=
  (∀ a : A, IsPresentedFunctionWithResidue g I (fun π : A →+* F => π a) a) ∧
  (∀ (f f' : (A →+* F) → F) a b, IsPresentedFunctionWithResidue g I f a → IsPresentedFunctionWithResidue g I f' b →
    IsPresentedFunctionWithResidue g I (fun π => f π + f' π) (a + b) ∧ IsPresentedFunctionWithResidue g I (fun π => f π * f' π) (a * b) ∧
      IsPresentedFunctionWithResidue g I (fun π => - f π) (- a)) ∧
  (∀ (f : (A →+* F) → F) a b, IsPresentedFunctionWithResidue g I f a → a - b ∈ I → IsPresentedFunctionWithResidue g I f b) ∧
  (∀ (f f' : (A →+* F) → F) a, IsPresentedFunctionWithResidue g I f a → (∀ π, Desingularization.HenselianFunctions.IsAdmissible I π → f' π = f π) → IsPresentedFunctionWithResidue g I f' a) ∧
  (∀ (f : (A →+* F) → F) a, IsPresentedFunctionWithResidue g I f a → ∀ π, Desingularization.HenselianFunctions.IsAdmissible I π → ‖f π - π a‖ < 1 ∧ ‖f π‖ ≤ 1) ∧
  (∀ (f : (A →+* F) → F) a u, IsPresentedFunctionWithResidue g I f a → u * a - 1 ∈ I → IsPresentedFunctionWithResidue g I (fun π => (f π)⁻¹) u)

def PresentedFunctionImplicitRoots : Prop := ∀ (B : Type u) [CommRing B] (T : (A →+* F) → (B →+* F)) (τ : B →+* A ⧸ I),
  (∀ b a, Ideal.Quotient.mk I a = τ b → IsPresentedFunctionWithResidue g I (fun π => T π b) a) →
  ∀ (m : ℕ) (G : Fin m → MvPolynomial (Fin m) B) (y₀ : Fin m → A),
  (∀ i, eval₂ τ (fun l => Ideal.Quotient.mk I (y₀ l)) (G i) = 0) →
  IsUnit (Matrix.det (Matrix.of fun i j => eval₂ τ (fun l => Ideal.Quotient.mk I (y₀ l)) (pderiv j (G i)))) →
  ∃ y : (A →+* F) → Fin m → F, (∀ l, IsPresentedFunctionWithResidue g I (fun π => y π l) (y₀ l)) ∧
    ∀ π, Desingularization.HenselianFunctions.IsAdmissible I π → ∀ i, eval₂ (T π) (y π) (G i) = 0

def IsGroundLinked {B : Type u} [CommRing B] (g' : Subring B) (T : (A →+* F) → (B →+* F)) (τ : B →+* A ⧸ I) : Prop :=
  IsGround g' → IsGround g ∧ ∃ ι : g' →+* g, Function.Surjective ι ∧ (∀ c : g', τ c = Ideal.Quotient.mk I (ι c)) ∧
    ∀ π, Desingularization.HenselianFunctions.IsAdmissible I π → ∃ θ : ℝ, θ < 1 ∧ ∀ c : g', ‖T π c - π (ι c)‖ ≤ θ

def PresentedFunctionComp : Prop := ∀ (B : Type u) [CommRing B] (g' : Subring B) (J : Ideal B) (T : (A →+* F) → (B →+* F))
  (τ : B →+* A ⧸ I), IsGroundLinked A F g I g' T τ →
  (∀ b a, Ideal.Quotient.mk I a = τ b → IsPresentedFunctionWithResidue g I (fun π => T π b) a) → (∀ b ∈ J, τ b = 0) →
  (∀ π, Desingularization.HenselianFunctions.IsAdmissible I π → Desingularization.HenselianFunctions.IsAdmissible J (T π)) ∧
  ∀ (f : (B →+* F) → F) b a, IsPresentedFunctionWithResidue g' J f b → Ideal.Quotient.mk I a = τ b → IsPresentedFunctionWithResidue g I (fun π => f (T π)) a

def PresentedFunctionFiniteExt : Prop := ∀ (E : Type u) [CommRing E] [Algebra A E] [Module.Free A E] [Module.Finite A E]
  (f : (E →+* F) → F), IsPresentedFunction (g.map (algebraMap A E)) (I.map (algebraMap A E)) f →
  ∃ (N : ℕ) (c : Fin N → (A →+* F) → F), (∀ i, IsPresentedFunction g I (c i)) ∧ ∀ π, Desingularization.HenselianFunctions.IsAdmissible I π → ∀ z : F,
    (z ^ N + ∑ i : Fin N, c i π * z ^ (i : ℕ) = 0 ↔ ∃ χ : E →+* F, χ.comp (algebraMap A E) = π ∧ f χ = z)
end

def ForAllGroundedPairs (X : ∀ (A : Type u) [CommRing A] (F : Type u) [NormedField F] (_ : Subring A) (_ : Ideal A), Prop) : Prop :=
  ∀ (A : Type u) [CommRing A] (F : Type u) [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]
    (g : Subring A) (I : Ideal A), X A F g I

def PresentedFunctionIdentityPrinciple : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K F : Type u) [Field K] [CharP K p] [NormedField F] [IsUltrametricDist F]
    [CompleteSpace F] [IsAlgClosed F] (v : Valuation K ℝ≥0) (R : Subring K) (g : Subring R) (D : ℕ) (t : Fin D → K),
    Desingularization.LogResolution.ThickLocalUniformization.IsThickPBasisRing p v R t → ∀ P : K →+* F, (∀ f, ‖P f‖₊ = v f) →
    (∀ (m : Ideal R), (∀ r, r ∈ m ↔ v (r : K) < 1) → ∀ f : (R →+* F) → F, IsPresentedFunction g m f → f (P.comp R.subtype) = 0 →
      ∀ π, Desingularization.HenselianFunctions.IsAdmissible m π → f π = 0) ∧
    (∀ (e : ℕ) (s : Fin e → F) (r : Fin e → ℝ), (∀ i, 0 < r i) → (∀ i, ‖s i‖ ≤ 1) →
      Desingularization.LogResolution.ThickLocalUniformization.IsGaussWithRadii (P.comp R.subtype) s r → ∀ f : (MvPolynomial (Fin e) R →+* F) → F,
      IsPresentedFunction (g.map C) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) f → f (Desingularization.HenselianFunctions.evalPoint (P.comp R.subtype) s) = 0 → ∀ π, Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) π → f π = 0) ∧
    ∀ (e : ℕ) (s₀ : Fin e → F) (ν : K), ν ≠ 0 → v ν ≤ 1 → Desingularization.HenselianFunctions.IsGaussPoint (P.comp v.integer.subtype) s₀ →
      ∀ f : (MvPolynomial (Fin e) R →+* F) → F, IsPresentedFunction (g.map C) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) f →
        f (Desingularization.HenselianFunctions.evalPoint (P.comp R.subtype) fun i => P ν * s₀ i) = 0 → ∀ π, Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) π → f π = 0

def PresentedFunctionOverconvergence : Prop := ∀ (K : Type u) [Field K] (v : Valuation K ℝ≥0) (γ : Subfield K), (∀ c ∈ γ, c ≠ 0 → v c = 1) →
  ∀ (F : Type u) [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] (e : ℕ)
  (f : (MvPolynomial (Fin e) v.integer →+* F) → F), IsPresentedFunction (groundPolynomial γ v.integer e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e) f →
  ∀ (P₀ : v.integer →+* F) (s₀ : Fin e → F) (θ : ℝ≥0) (ϖ : v.integer),
  (∀ r : v.integer, ‖P₀ r‖₊ = v (r : K)) → Desingularization.HenselianFunctions.IsGaussPoint P₀ s₀ → ‖f (Desingularization.HenselianFunctions.evalPoint P₀ s₀)‖₊ ≤ θ → θ < v (ϖ : K) →
  (∃ r : K, r ≠ 0 ∧ v r < 1) →
  ∃ ρ : ℝ≥0, ρ < 1 ∧ ∀ ν : v.integer, ρ < v (ν : K) → ∃ S : Finset K, (∀ r ∈ S, v r ≤ 1) ∧
    ∀ (R : Subring K) (hR : R ≤ v.integer), γ.toSubring ≤ R → (↑S : Set K) ⊆ R →
      ∃ f' : (MvPolynomial (Fin e) R →+* F) → F, IsPresentedFunctionWithResidue (groundPolynomial γ R e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e) f' 0 ∧
        ∀ (P : v.integer →+* F) (s : Fin e → F), (∀ r : v.integer, ‖P r‖₊ = v (r : K)) → (∀ i, ‖s i‖ ≤ 1) →
          f (Desingularization.HenselianFunctions.evalPoint P s) = P ϖ * f' (Desingularization.HenselianFunctions.evalPoint (P.comp (Subring.inclusion hR)) fun i => P ν * s i)

def PresentedFunctionTateExpansion : Prop := ∀ (A : Type u) [CommRing A] (g : Subring A) (I : Ideal A) (F : Type u) [NormedField F]
  [IsUltrametricDist F] [CompleteSpace F] (e : ℕ) (f : (MvPolynomial (Fin e) A →+* F) → F) (b₀ : MvPolynomial (Fin e) A),
  IsPresentedFunctionWithResidue (g.map C) (I.map C) f b₀ →
  ∃ c : (A →+* F) → (Fin e →₀ ℕ) → F, (∀ d, IsPresentedFunctionWithResidue g I (fun π => c π d) (b₀.coeff d)) ∧
    ∀ π, Desingularization.HenselianFunctions.IsAdmissible I π → (∀ d, ‖c π d‖ ≤ 1) ∧ Tendsto (c π) cofinite (𝓝 0) ∧
      ∀ σ : Fin e → F, (∀ i, ‖σ i‖ ≤ 1) → HasSum (fun d => c π d * ∏ i, σ i ^ d i) (f (eval₂Hom π σ))

def PresentedFunctionBasics : Prop := Desingularization.HenselianFunctions.IsTrueForAlgClosedUltrametric.{u} Desingularization.HenselianFunctions.ExistsUniqueHenselSolution ∧ ForAllGroundedPairs.{u} PresentedFunctionRingOps ∧ ForAllGroundedPairs.{u} PresentedFunctionImplicitRoots ∧ ForAllGroundedPairs.{u} PresentedFunctionComp

end Desingularization.LogResolution.PushedBall
