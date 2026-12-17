import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.JacobianAndRescaling
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

structure HenselSystem (A : Type u) [CommRing A] (I : Ideal A) where
  m : ℕ
  G : Fin m → MvPolynomial (Fin m) A
  y₀ : Fin m → A
  hG : ∀ i, aeval y₀ (G i) ∈ I
  hJ : ∃ u : A, u * (jacobian G y₀).det - 1 ∈ I

variable {A : Type u} [CommRing A] {F : Type u} [NormedField F]

def IsAdmissiblePoint (I : Ideal A) (π : A →+* F) : Prop := (∀ a, ‖π a‖ ≤ 1) ∧ ∀ a ∈ I, ‖π a‖ < 1

def HenselSystem.IsHenselSolution {I : Ideal A} (p : HenselSystem A I) (π : A →+* F) (y : Fin p.m → F) : Prop :=
  (∀ i, eval₂ π y (p.G i) = 0) ∧ ∀ i, ‖y i - π (p.y₀ i)‖ < 1

def IsHenselianFunctionWithResidue (I : Ideal A) (f : (A →+* F) → F) (a₀ : A) : Prop :=
  ∃ (p : HenselSystem A I) (z : MvPolynomial (Fin p.m) A), aeval p.y₀ z - a₀ ∈ I ∧
    ∀ π, IsAdmissiblePoint I π → ∀ y, p.IsHenselSolution π y → f π = eval₂ π y z

def IsHenselianFunction (I : Ideal A) (f : (A →+* F) → F) : Prop := ∃ a₀, IsHenselianFunctionWithResidue I f a₀

section
variable (A) (I : Ideal A) (F)

def ExistsUniqueHenselSolution : Prop := ∀ (p : HenselSystem A I) (π : A →+* F), IsAdmissiblePoint I π → ∃! y, p.IsHenselSolution π y

def HenselianFunctionRingOps : Prop :=
  (∀ a : A, IsHenselianFunctionWithResidue I (fun π : A →+* F => π a) a) ∧
  (∀ (f g : (A →+* F) → F) a b, IsHenselianFunctionWithResidue I f a → IsHenselianFunctionWithResidue I g b →
    IsHenselianFunctionWithResidue I (fun π => f π + g π) (a + b) ∧ IsHenselianFunctionWithResidue I (fun π => f π * g π) (a * b) ∧ IsHenselianFunctionWithResidue I (fun π => - f π) (- a)) ∧
  (∀ (f : (A →+* F) → F) a b, IsHenselianFunctionWithResidue I f a → a - b ∈ I → IsHenselianFunctionWithResidue I f b) ∧
  (∀ (f g : (A →+* F) → F) a, IsHenselianFunctionWithResidue I f a → (∀ π, IsAdmissiblePoint I π → g π = f π) → IsHenselianFunctionWithResidue I g a) ∧
  (∀ (f : (A →+* F) → F) a, IsHenselianFunctionWithResidue I f a → ∀ π, IsAdmissiblePoint I π → ‖f π - π a‖ < 1 ∧ ‖f π‖ ≤ 1) ∧
  (∀ (f : (A →+* F) → F) a u, IsHenselianFunctionWithResidue I f a → u * a - 1 ∈ I → IsHenselianFunctionWithResidue I (fun π => (f π)⁻¹) u)

def HenselianFunctionHensel : Prop := ∀ (B : Type u) [CommRing B] (T : (A →+* F) → (B →+* F)) (τ : B →+* A ⧸ I),
  (∀ b a, Ideal.Quotient.mk I a = τ b → IsHenselianFunctionWithResidue I (fun π => T π b) a) →
  ∀ (m : ℕ) (G : Fin m → MvPolynomial (Fin m) B) (y₀ : Fin m → A),
  (∀ i, eval₂ τ (fun l => Ideal.Quotient.mk I (y₀ l)) (G i) = 0) →
  IsUnit (Matrix.det (Matrix.of fun i j => eval₂ τ (fun l => Ideal.Quotient.mk I (y₀ l)) (pderiv j (G i)))) →
  ∃ y : (A →+* F) → Fin m → F, (∀ l, IsHenselianFunctionWithResidue I (fun π => y π l) (y₀ l)) ∧
    ∀ π, IsAdmissiblePoint I π → ∀ i, eval₂ (T π) (y π) (G i) = 0

def HenselianFunctionComp : Prop := ∀ (B : Type u) [CommRing B] (J : Ideal B) (T : (A →+* F) → (B →+* F)) (τ : B →+* A ⧸ I),
  (∀ b a, Ideal.Quotient.mk I a = τ b → IsHenselianFunctionWithResidue I (fun π => T π b) a) → (∀ b ∈ J, τ b = 0) →
  (∀ π, IsAdmissiblePoint I π → IsAdmissiblePoint J (T π)) ∧
  ∀ (f : (B →+* F) → F) b a, IsHenselianFunctionWithResidue J f b → Ideal.Quotient.mk I a = τ b → IsHenselianFunctionWithResidue I (fun π => f (T π)) a

def HenselianFunctionIdentity : Prop := IsDomain A → IsIntegrallyClosed A → I.IsPrime →
  ∀ (f : (A →+* F) → F), IsHenselianFunction I f → ∀ π₀, IsAdmissiblePoint I π₀ → Function.Injective π₀ → f π₀ = 0 →
  ∀ π, IsAdmissiblePoint I π → f π = 0

def HenselianFunctionFiniteFree : Prop := ∀ (E : Type u) [CommRing E] [Algebra A E] [Module.Free A E] [Module.Finite A E]
  (g : (E →+* F) → F), IsHenselianFunction (I.map (algebraMap A E)) g →
  ∃ (N : ℕ) (c : Fin N → (A →+* F) → F), (∀ i, IsHenselianFunction I (c i)) ∧ ∀ π, IsAdmissiblePoint I π → ∀ z : F,
    (z ^ N + ∑ i : Fin N, c i π * z ^ (i : ℕ) = 0 ↔ ∃ χ : E →+* F, χ.comp (algebraMap A E) = π ∧ g χ = z)
end

def IsTrueForCompleteAlgClosed (X : ∀ (A : Type u) [CommRing A] (F : Type u) [NormedField F] (_ : Ideal A), Prop) : Prop :=
  ∀ (A : Type u) [CommRing A] (F : Type u) [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]
    (I : Ideal A), X A F I

noncomputable def extendedMaximalIdeal {K : Type u} [Field K] (v : Valuation K ℝ≥0) (R : Subring K) (e : ℕ) : Ideal (MvPolynomial (Fin e) R) :=
  Ideal.span {p | ∃ r : R, v (r : K) < 1 ∧ p = C r}

noncomputable def evalPoint {R : Type u} [CommRing R] {e : ℕ} (Q : R →+* F) (s : Fin e → F) : MvPolynomial (Fin e) R →+* F :=
  eval₂Hom Q s

def IsGaussPoint {R : Type u} [CommRing R] {e : ℕ} (Q : R →+* F) (s : Fin e → F) : Prop :=
  (∀ i, ‖s i‖ ≤ 1) ∧ ∀ (p : MvPolynomial (Fin e) R) d, ‖Q (p.coeff d)‖ ≤ ‖evalPoint Q s p‖

def HenselianFunctionOverconvergent : Prop := ∀ (K : Type u) [Field K] (v : Valuation K ℝ≥0) (F : Type u) [NormedField F]
  [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] (e : ℕ)
  (f : (MvPolynomial (Fin e) v.integer →+* F) → F), IsHenselianFunction (extendedMaximalIdeal v v.integer e) f →
  ∀ (P₀ : v.integer →+* F) (s₀ : Fin e → F) (θ : ℝ≥0) (ϖ : v.integer),
  (∀ r : v.integer, ‖P₀ r‖₊ = v (r : K)) → IsGaussPoint P₀ s₀ → ‖f (evalPoint P₀ s₀)‖₊ ≤ θ → θ < v (ϖ : K) →
  (∃ r : K, r ≠ 0 ∧ v r < 1) →
  ∃ ρ : ℝ≥0, ρ < 1 ∧ ∀ ν : v.integer, ρ < v (ν : K) → ∃ S : Finset K, (∀ r ∈ S, v r ≤ 1) ∧
    ∀ (R : Subring K) (hR : R ≤ v.integer), (↑S : Set K) ⊆ R →
      ∃ f' : (MvPolynomial (Fin e) R →+* F) → F, IsHenselianFunctionWithResidue (extendedMaximalIdeal v R e) f' 0 ∧
        ∀ (P : v.integer →+* F) (s : Fin e → F), (∀ r : v.integer, ‖P r‖₊ = v (r : K)) → (∀ i, ‖s i‖ ≤ 1) →
          f (evalPoint P s) = P ϖ * f' (evalPoint (P.comp (Subring.inclusion hR)) fun i => P ν * s i)

def HenselianFunctionsForCompleteAlgClosed : Prop := IsTrueForCompleteAlgClosed.{u} ExistsUniqueHenselSolution ∧ IsTrueForCompleteAlgClosed.{u} HenselianFunctionRingOps ∧ IsTrueForCompleteAlgClosed.{u} HenselianFunctionHensel ∧ IsTrueForCompleteAlgClosed.{u} HenselianFunctionComp

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
