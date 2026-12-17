import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.SharpPresentation
open MvPolynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

variable {κ : Type u} [Field κ] {A : Type u} [CommRing A] [Algebra κ A]

structure ImplicitPresentation (κ : Type u) [Field κ] [Algebra κ A] (I : Ideal A) where
  m : ℕ
  r : ℕ
  n : Fin r → ℕ
  arg : ∀ l, Fin (n l) → Fin m
  φ : ∀ l, MvPowerSeries (Fin (n l)) κ
  G : Fin m → MvPolynomial (Fin m ⊕ Fin r) A
  y₀ : Fin m → A
  harg : ∀ l i, y₀ (arg l i) ∈ I
  hG : ∀ j, aeval (Sum.elim y₀ fun l => algebraMap κ A (φ l 0)) (G j) ∈ I
  hJ : ∃ u : A, u * (Matrix.of fun (j a : Fin m) =>
      aeval (Sum.elim y₀ fun l => algebraMap κ A (φ l 0)) (pderiv (Sum.inl a) (G j)) +
        ∑ l : Fin r, aeval (Sum.elim y₀ fun l => algebraMap κ A (φ l 0)) (pderiv (Sum.inr l) (G j)) *
          ∑ i : Fin (n l), if arg l i = a then algebraMap κ A (φ l (Finsupp.single i 1)) else 0).det - 1 ∈ I

section
variable {I : Ideal A} {F : Type u} [NormedField F]

noncomputable def ImplicitPresentation.seriesValue (P : ImplicitPresentation κ I) (π : A →+* F) (y : Fin P.m → F) (l : Fin P.r) : F :=
  ∑' d : Fin (P.n l) →₀ ℕ, π (algebraMap κ A (P.φ l d)) * ∏ i, y (P.arg l i) ^ d i

def ImplicitPresentation.IsSolutionAt (P : ImplicitPresentation κ I) (π : A →+* F) (y : Fin P.m → F) : Prop :=
  (∀ j, eval₂ π (Sum.elim y (P.seriesValue π y)) (P.G j) = 0) ∧ ∀ a, ‖y a - π (P.y₀ a)‖ < 1

variable (κ I)

def IsPresentedFunctionWithResidue (f : (A →+* F) → F) (a₀ : A) : Prop :=
  ∃ (P : ImplicitPresentation κ I) (z : MvPolynomial (Fin P.m ⊕ Fin P.r) A),
    aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) z - a₀ ∈ I ∧
    ∀ π, IsAdmissible I π → ∀ y, P.IsSolutionAt π y → f π = eval₂ π (Sum.elim y (P.seriesValue π y)) z

def IsHenselFunction (f : (A →+* F) → F) : Prop := ∃ a₀, IsPresentedFunctionWithResidue κ I f a₀

def ExistsUniqueSolution : Prop := ∀ (P : ImplicitPresentation κ I) (π : A →+* F), IsAdmissible I π → ∃! y, P.IsSolutionAt π y

def ClosedUnderRingOperations : Prop :=
  (∀ a : A, IsPresentedFunctionWithResidue κ I (fun π : A →+* F => π a) a) ∧
  (∀ (f g : (A →+* F) → F) a b, IsPresentedFunctionWithResidue κ I f a → IsPresentedFunctionWithResidue κ I g b →
    IsPresentedFunctionWithResidue κ I (fun π => f π + g π) (a + b) ∧ IsPresentedFunctionWithResidue κ I (fun π => f π * g π) (a * b) ∧
    IsPresentedFunctionWithResidue κ I (fun π => - f π) (- a)) ∧
  (∀ (f : (A →+* F) → F) a b, IsPresentedFunctionWithResidue κ I f a → a - b ∈ I → IsPresentedFunctionWithResidue κ I f b) ∧
  (∀ (f g : (A →+* F) → F) a, IsPresentedFunctionWithResidue κ I f a → (∀ π, IsAdmissible I π → g π = f π) → IsPresentedFunctionWithResidue κ I g a) ∧
  (∀ (f : (A →+* F) → F) a, IsPresentedFunctionWithResidue κ I f a → ∀ π, IsAdmissible I π → ‖f π - π a‖ < 1 ∧ ‖f π‖ ≤ 1) ∧
  (∀ (f : (A →+* F) → F) a u, IsPresentedFunctionWithResidue κ I f a → u * a - 1 ∈ I → IsPresentedFunctionWithResidue κ I (fun π => (f π)⁻¹) u)

def ClosedUnderImplicitFunctions : Prop := ∀ (B : Type u) [CommRing B] (T : (A →+* F) → (B →+* F)) (τ : B →+* A ⧸ I),
  (∀ b a, Ideal.Quotient.mk I a = τ b → IsPresentedFunctionWithResidue κ I (fun π => T π b) a) →
  ∀ (m : ℕ) (G : Fin m → MvPolynomial (Fin m) B) (y₀ : Fin m → A),
  (∀ i, eval₂ τ (fun l => Ideal.Quotient.mk I (y₀ l)) (G i) = 0) →
  IsUnit (Matrix.det (Matrix.of fun i j => eval₂ τ (fun l => Ideal.Quotient.mk I (y₀ l)) (pderiv j (G i)))) →
  ∃ y : (A →+* F) → Fin m → F, (∀ l, IsPresentedFunctionWithResidue κ I (fun π => y π l) (y₀ l)) ∧
    ∀ π, IsAdmissible I π → ∀ i, eval₂ (T π) (y π) (G i) = 0

def HenselPullbackClosed {p e : ℕ} (t : TaylorDatum κ p e) : Prop := ∀ (B : Type u) [CommRing B] [Algebra κ B] (J : Ideal B)
  (T : (A →+* F) → (B →+* F)) (τ : B →+* A ⧸ I),
  (∀ b a, Ideal.Quotient.mk I a = τ b → IsPresentedFunctionWithResidue κ I (fun π => T π b) a) → (∀ b ∈ J, τ b = 0) →
  (∀ b, IsPresentedFunctionWithResidue κ I (fun π => T π (algebraMap κ B (t.s b)) - π (algebraMap κ A (t.s b))) 0) →
  (∀ π, IsAdmissible I π → IsTwist t (π.comp (algebraMap κ A))
    (fun b => T π (algebraMap κ B (t.s b)) - π (algebraMap κ A (t.s b))) ((T π).comp (algebraMap κ B))) →
  (∀ π, IsAdmissible I π → IsAdmissible J (T π)) ∧
  ∀ (f : (B →+* F) → F) b a, IsPresentedFunctionWithResidue κ J f b → Ideal.Quotient.mk I a = τ b → IsPresentedFunctionWithResidue κ I (fun π => f (T π)) a

def ExistsAdicCompletionRepresentative : Prop := IsNoetherianRing A → ∀ f : (A →+* F) → F, IsHenselFunction κ I f →
  ∃ â : AdicCompletion I A, ∀ π, IsAdmissible I π → ∀ π', IsCompletionExtension I π π' → f π = π' â

def IdentityPrinciple : Prop := IsNoetherianRing A → ∀ f : (A →+* F) → F, IsHenselFunction κ I f →
  ∀ π₀ π₀', IsAdmissible I π₀ → IsCompletionExtension I π₀ π₀' → Function.Injective π₀' → f π₀ = 0 → ∀ π, IsAdmissible I π → f π = 0

end

def ForallCompleteAlgClosed (κ : Type u) [Field κ]
    (X : ∀ (A : Type u) [CommRing A] [Algebra κ A] (F : Type u) [NormedField F] (_ : Ideal A), Prop) : Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra κ A] (F : Type u) [NormedField F] [IsUltrametricDist F] [CompleteSpace F]
    [IsAlgClosed F] (I : Ideal A), X A F I

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions
