import Mathlib
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.PositiveCharUniformization

abbrev StandardSemistableRing (O : Type u) [CommRing O] (r : ℕ) (π : O) : Type u :=
  MvPolynomial (Fin (r + 1)) O ⧸
    Ideal.span {(∏ i : Fin (r + 1), (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) O)) -
      MvPolynomial.C π}

abbrev SemistablePolynomialRing (O : Type u) [CommRing O] (r c s : ℕ) (π : O) : Type u :=
  MvPolynomial (Fin c ⊕ Fin s) (StandardSemistableRing O r π)

noncomputable def SemistablePolynomialRing.semistableVar (O : Type u) [CommRing O] (r c s : ℕ) (π : O) (i : Fin (r + 1)) :
    SemistablePolynomialRing O r c s π :=
  MvPolynomial.C (Ideal.Quotient.mk _ (MvPolynomial.X i))

noncomputable def SemistablePolynomialRing.smallVar (O : Type u) [CommRing O] (r c s : ℕ) (π : O) (j : Fin c) :
    SemistablePolynomialRing O r c s π :=
  MvPolynomial.X (Sum.inl j)

noncomputable def SemistablePolynomialRing.residueVar (O : Type u) [CommRing O] (r c s : ℕ) (π : O) (l : Fin s) :
    SemistablePolynomialRing O r c s π :=
  MvPolynomial.X (Sum.inr l)

def IsAlgClosedNontrivialCountableValued {C : Type u} [Field C] (vC : Valuation C ℝ≥0) : Prop :=
  IsAlgClosed C ∧ (∃ t : C, vC t ≠ 0 ∧ vC t ≠ 1) ∧ (Set.range vC).Countable

def IsEssFiniteTypeValuationExtension {C L : Type u} [Field C] [Field L] [Algebra C L] (vC : Valuation C ℝ≥0)
    (v : Valuation L ℝ≥0) : Prop :=
  Algebra.EssFiniteType C L ∧ ∀ a : C, v (algebraMap C L a) = vC a

def IsValueIndependent {C L : Type u} [Field C] [Field L] (vC : Valuation C ℝ≥0)
    (v : Valuation L ℝ≥0) {m : ℕ} (x : Fin m → L) : Prop :=
  (∀ i, x i ≠ 0) ∧ ∀ (a : Fin m → ℤ) (γ : C), γ ≠ 0 → ∏ i, v (x i) ^ a i = vC γ → a = 0

def IsResidueAlgIndependent {C L : Type u} [Field C] [Field L] [Algebra C L] (vC : Valuation C ℝ≥0)
    (v : Valuation L ℝ≥0) {m : ℕ} (W : Fin m → L) : Prop :=
  ∀ P : MvPolynomial (Fin m) C, (∀ d, vC (P.coeff d) ≤ 1) → (∃ d, vC (P.coeff d) = 1) →
    v (MvPolynomial.aeval W P) = 1

def IsRationalRank {C L : Type u} [Field C] [Field L] (vC : Valuation C ℝ≥0)
    (v : Valuation L ℝ≥0) (r : ℕ) : Prop :=
  (∃ x : Fin r → L, IsValueIndependent vC v x) ∧ ¬ ∃ x : Fin (r + 1) → L, IsValueIndependent vC v x

def IsResidueFieldTrdeg {C L : Type u} [Field C] [Field L] [Algebra C L] (vC : Valuation C ℝ≥0)
    (v : Valuation L ℝ≥0) (s : ℕ) : Prop :=
  (∃ W : Fin s → L, IsResidueAlgIndependent vC v W) ∧ ¬ ∃ W : Fin (s + 1) → L, IsResidueAlgIndependent vC v W

def HasTranscendenceBasisOfCard (C L : Type u) [Field C] [Field L] [Algebra C L] (n : ℕ) : Prop :=
  ∃ b : Fin n → L, IsTranscendenceBasis C b

def IsEtaleSemistableChart {C L : Type u} [Field C] [Field L] [Algebra C L] (vC : Valuation C ℝ≥0)
    (v : Valuation L ℝ≥0) {r c s : ℕ} (π : vC.integer) (R : Subalgebra vC.integer L)
    (x : Fin (r + 1) → L) (y : Fin c → L) (W : Fin s → L) : Prop :=
  π ≠ 0 ∧ vC (π : C) < 1 ∧
  (∃ (E : Subalgebra vC.integer L) (f : SemistablePolynomialRing vC.integer r c s π →ₐ[vC.integer] E),
    f.toRingHom.Etale ∧
    (∀ i, ((f (SemistablePolynomialRing.semistableVar vC.integer r c s π i) : E) : L) = x i) ∧
    (∀ j, ((f (SemistablePolynomialRing.smallVar vC.integer r c s π j) : E) : L) = y j) ∧
    (∀ l, ((f (SemistablePolynomialRing.residueVar vC.integer r c s π l) : E) : L) = W l) ∧
    (∀ e ∈ E, v e ≤ 1) ∧
    ∀ g : L, g ∈ R ↔ ∃ a ∈ E, ∃ b ∈ E, v b = 1 ∧ g = a / b) ∧
  IsFractionRing R L ∧
  (∀ i, v (x i) < 1) ∧ (∀ j, v (y j) < 1) ∧ IsResidueAlgIndependent vC v W ∧
  IsValueIndependent vC v (fun i : Fin r => x i.succ)

def IsMonomial {C L : Type u} [Field C] [Field L] [Algebra C L] {vC : Valuation C ℝ≥0}
    (R : Subalgebra vC.integer L) {r : ℕ} (x : Fin (r + 1) → L) (ψ : L) : Prop :=
  ∃ (γ : C) (a : Fin r → ℤ) (u : L), γ ≠ 0 ∧ u ≠ 0 ∧ u ∈ R ∧ u⁻¹ ∈ R ∧
    ψ = algebraMap C L γ * (∏ i : Fin r, x i.succ ^ a i) * u

def IsPseudouniformizerMultiple {C L : Type u} [Field C] [Field L] [Algebra C L] {vC : Valuation C ℝ≥0}
    (R : Subalgebra vC.integer L) (ψ : L) : Prop :=
  ∃ ϖ : C, vC ϖ < 1 ∧ ∃ g ∈ R, ψ = algebraMap C L ϖ * g

def MonomializesElement {C L : Type u} [Field C] [Field L] [Algebra C L] {vC : Valuation C ℝ≥0}
    (v : Valuation L ℝ≥0) (R : Subalgebra vC.integer L) {r : ℕ} (x : Fin (r + 1) → L)
    (ψ : L) : Prop :=
  IsMonomial R x ψ ∧ (v ψ ≤ 1 → ψ ∈ R) ∧ (v ψ < 1 → IsPseudouniformizerMultiple R ψ)

def HasMonomialDenominatorsOver {C L : Type u} [Field C] [Field L] [Algebra C L] {vC : Valuation C ℝ≥0}
    (A R : Subalgebra vC.integer L) {r : ℕ} (x : Fin (r + 1) → L) : Prop :=
  A ≤ R ∧ ∀ g ∈ R, ∃ a ∈ A, ∃ b ∈ A, IsMonomial R x b ∧ g = a / b

def HasLocalUniformizationMonomialDenominators {C L : Type u} [Field C] [Field L] [Algebra C L] (vC : Valuation C ℝ≥0)
    (v : Valuation L ℝ≥0) : Prop :=
  ∃ r s c : ℕ, IsRationalRank vC v r ∧ IsResidueFieldTrdeg vC v s ∧ HasTranscendenceBasisOfCard C L (r + s + c) ∧
    ∀ A : Subalgebra vC.integer L, A.FG → (∀ g ∈ A, v g ≤ 1) → IsFractionRing A L →
      ∀ Ψ : Finset L, (0 : L) ∉ Ψ →
        ∃ (π : vC.integer) (R : Subalgebra vC.integer L) (x : Fin (r + 1) → L)
          (y : Fin c → L) (W : Fin s → L),
          IsEtaleSemistableChart vC v π R x y W ∧ HasMonomialDenominatorsOver A R x ∧ ∀ ψ ∈ Ψ, MonomializesElement v R x ψ

def PosCharLocalUniformizationMonomialDenominators : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (C : Type u) [Field C] [CharP C p] (vC : Valuation C ℝ≥0),
    IsAlgClosedNontrivialCountableValued vC → ∀ (L : Type u) [Field L] [Algebra C L] (v : Valuation L ℝ≥0),
      IsEssFiniteTypeValuationExtension vC v → HasLocalUniformizationMonomialDenominators vC v

end Desingularization.SemistableReduction.PositiveCharUniformization
