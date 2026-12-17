import Mathlib
open MvPolynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties

structure TaylorDatum (k : Type u) [Field k] (p e : ℕ) where
  s : Fin e → k
  pb : ∀ c : k, ∃ a : (Fin e → Fin p) → k, c = ∑ I, (∏ b, s b ^ (I b : ℕ)) * a I ^ p
  T : k →+* MvPowerSeries (Fin e) k
  const : ∀ c, T c 0 = c
  var : ∀ b n, T (s b) n = if n = 0 then s b else if n = Finsupp.single b 1 then 1 else 0

variable {k : Type u} [Field k] {p e : ℕ}

noncomputable def TaylorDatum.derivation (t : TaylorDatum k p e) (b : Fin e) (c : k) : k := t.T c (Finsupp.single b 1)

section
variable {F : Type u} [NormedField F]

def IsTwist (t : TaylorDatum k p e) (π : k →+* F) (σ : Fin e → F) (χ : k →+* F) : Prop :=
  (∀ b, χ (t.s b) = π (t.s b) + σ b) ∧ ∃ θ : ℝ, θ < 1 ∧ ∀ c, ‖χ c - π c‖ ≤ θ

def TwistExistsUnique (t : TaylorDatum k p e) (F : Type u) [NormedField F] : Prop :=
  ∀ (π : k →+* F) (σ : Fin e → F), (∀ c, ‖π c‖ ≤ 1) → (∀ b, ‖σ b‖ < 1) → ∃! χ : k →+* F, IsTwist t π σ χ

variable {A : Type u} [CommRing A] [Algebra k A]

def IsAdmissible (I : Ideal A) (π : A →+* F) : Prop := (∀ a, ‖π a‖ ≤ 1) ∧ ∀ a ∈ I, ‖π a‖ < 1
end

abbrev SharpVariable (m g e q : ℕ) := Fin m ⊕ (Fin g × Fin e) ⊕ (Fin g × Fin q)

abbrev SharpUnknown (m g e : ℕ) := Fin m ⊕ (Fin g × Fin e)

variable {A : Type u} [CommRing A] [Algebra k A]

structure SharpPresentation (t : TaylorDatum k p e) (I : Ideal A) where
  m : ℕ
  g : ℕ
  q : ℕ
  c : Fin q → k
  G : SharpUnknown m g e → MvPolynomial (SharpVariable m g e q) A
  y₀ : Fin m → A
  hG : ∀ i, aeval (Sum.elim y₀ (Sum.elim (fun _ => 0) fun il => algebraMap k A (c il.2))) (G i) ∈ I
  hJ : ∃ u : A, u * (Matrix.of fun (i j : SharpUnknown m g e) =>
      let r : SharpVariable m g e q → A := Sum.elim y₀ (Sum.elim (fun _ => 0) fun il => algebraMap k A (c il.2))
      match j with
      | Sum.inl y => aeval r (pderiv (Sum.inl y) (G i))
      | Sum.inr ib => aeval r (pderiv (Sum.inr (Sum.inl ib)) (G i)) +
          ∑ l : Fin q, aeval r (pderiv (Sum.inr (Sum.inr (ib.1, l))) (G i)) * algebraMap k A (t.derivation ib.2 (c l))).det - 1 ∈ I

section
variable {t : TaylorDatum k p e} {I : Ideal A} {F : Type u} [NormedField F]

variable (t I)

def IsCompletionExtension (π : A →+* F) (π' : AdicCompletion I A →+* F) : Prop :=
  π'.comp (algebraMap A (AdicCompletion I A)) = π ∧ IsAdmissible (I.map (algebraMap A (AdicCompletion I A))) π'

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties
