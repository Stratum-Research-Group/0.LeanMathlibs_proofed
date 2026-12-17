import Mathlib
import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness

noncomputable def integralClosure {C : Type u} [Field C] {vC : Valuation C ℝ≥0} {K : Type u} [Field K] [Algebra C K]
    (A : Subalgebra vC.integer K) : Subalgebra vC.integer K := Algebra.adjoin vC.integer {x | IsIntegral A x}

def GeneratesFractionField {C : Type u} [Field C] {vC : Valuation C ℝ≥0} {K : Type u} [Field K] [Algebra C K]
    (A : Subalgebra vC.integer K) : Prop := ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b

def IntegralClosureFiniteType {C : Type u} [Field C] (vC : Valuation C ℝ≥0) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra C K] (A : Subalgebra vC.integer K), A.FG → GeneratesFractionField A → (integralClosure A).FG

def ExistsEtaleChartForValuedFunctionFields {C : Type u} [Field C] (vC : Valuation C ℝ≥0) : Prop :=
  ∀ (L : Type u) [Field L] [Algebra C L] (v : Valuation L ℝ≥0), Desingularization.SemistableReduction.PositiveCharUniformization.IsEssFiniteTypeValuationExtension vC v → Desingularization.SemistableReduction.PositiveCharUniformization.HasLocalUniformizationMonomialDenominators vC v

def HasGaussNormOne {C : Type u} [Field C] (vC : Valuation C ℝ≥0) {n : ℕ} (Q : MvPolynomial (Fin n) C) : Prop :=
  (∀ d, vC (Q.coeff d) ≤ 1) ∧ ∃ d, vC (Q.coeff d) = 1

noncomputable def polynomialRing {C : Type u} [Field C] (vC : Valuation C ℝ≥0) {K : Type u} [Field K] [Algebra C K] {n : ℕ} (t : Fin n → K) :
    Subalgebra vC.integer K := Algebra.adjoin vC.integer (Set.range t)

noncomputable def gaussRing {C : Type u} [Field C] (vC : Valuation C ℝ≥0) {K : Type u} [Field K] [Algebra C K] {n : ℕ} (t : Fin n → K) :
    Subalgebra vC.integer K :=
  Algebra.adjoin vC.integer (Set.range t ∪ {x | ∃ Q : MvPolynomial (Fin n) C, HasGaussNormOne vC Q ∧ x = (MvPolynomial.aeval t Q)⁻¹})

def FinitePresentationOfFiniteTorsionFreeMvPolynomial : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [ValuationRing O] (N : ℕ) (Q : Type u) [AddCommGroup Q] [Module O Q]
    [Module (MvPolynomial (Fin N) O) Q] [IsScalarTower O (MvPolynomial (Fin N) O) Q],
    Module.Finite (MvPolynomial (Fin N) O) Q → (∀ (a : O) (q : Q), a • q = 0 → a = 0 ∨ q = 0) →
    Module.FinitePresentation (MvPolynomial (Fin N) O) Q

def IntegralClosureFiniteOverField (C : Type u) [Field C] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra C K] (A : Subalgebra C K), Algebra.EssFiniteType C K → A.FG →
    ∃ b : Finset K, ∀ x : K, IsIntegral A x ↔ x ∈ Submodule.span A (b : Set K)

def ValuationRingEssFiniteTypeOfGaussExtension {C : Type u} [Field C] (vC : Valuation C ℝ≥0) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra C K] (n : ℕ) (t : Fin n → K) (w : Valuation K ℝ≥0), IsTranscendenceBasis C t →
    Algebra.EssFiniteType C K → (∀ a : C, w (algebraMap C K a) = vC a) → Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent vC w t →
    ∃ E : Subalgebra vC.integer K, E.FG ∧ (∀ e ∈ E, w e ≤ 1) ∧ ∀ g : K, w g ≤ 1 → ∃ a ∈ E, ∃ b ∈ E, w b = 1 ∧ g = a / b

def GaussRingIntegralClosureFinite {C : Type u} [Field C] (vC : Valuation C ℝ≥0) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra C K] (n : ℕ) (t : Fin n → K), IsTranscendenceBasis C t → Algebra.EssFiniteType C K →
    ∃ b : Finset K, ∀ x : K, IsIntegral (gaussRing vC t) x ↔ x ∈ Submodule.span (gaussRing vC t) (b : Set K)

def PolynomialRingIntegralClosureFinite {C : Type u} [Field C] (vC : Valuation C ℝ≥0) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra C K] (n : ℕ) (t : Fin n → K), IsTranscendenceBasis C t → Algebra.EssFiniteType C K →
    ∃ b : Finset K, ∀ x : K, IsIntegral (polynomialRing vC t) x ↔ x ∈ Submodule.span (polynomialRing vC t) (b : Set K)

def ValuationRingEssFiniteTypeOfEtaleCharts : Prop :=
  ∀ (C : Type u) [Field C] (vC : Valuation C ℝ≥0), Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued vC → ExistsEtaleChartForValuedFunctionFields vC → ValuationRingEssFiniteTypeOfGaussExtension vC

def GaussRingIntegralClosureFiniteOfEssFiniteType : Prop :=
  ∀ (C : Type u) [Field C] (vC : Valuation C ℝ≥0), Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued vC → ValuationRingEssFiniteTypeOfGaussExtension vC → GaussRingIntegralClosureFinite vC

def PolynomialRingIntegralClosureFiniteOfGaussRing : Prop :=
  FinitePresentationOfFiniteTorsionFreeMvPolynomial.{u} → ∀ (C : Type u) [Field C] (vC : Valuation C ℝ≥0), Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued vC → IntegralClosureFiniteOverField C → GaussRingIntegralClosureFinite vC → PolynomialRingIntegralClosureFinite vC

def IntegralClosureFiniteTypeOfPolynomialRing : Prop :=
  ∀ (C : Type u) [Field C] (vC : Valuation C ℝ≥0), Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued vC → IntegralClosureFiniteOverField C → PolynomialRingIntegralClosureFinite vC → IntegralClosureFiniteType vC

theorem integralClosureFiniteType_of_isAlgClosedNontrivialCountableValued (h0 : FinitePresentationOfFiniteTorsionFreeMvPolynomial.{u}) (h1 : ValuationRingEssFiniteTypeOfEtaleCharts.{u}) (h2 : GaussRingIntegralClosureFiniteOfEssFiniteType.{u}) (h3 : PolynomialRingIntegralClosureFiniteOfGaussRing.{u}) (h4 : IntegralClosureFiniteTypeOfPolynomialRing.{u})
    (C : Type u) [Field C] (vC : Valuation C ℝ≥0) (hg : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued vC) (hF : IntegralClosureFiniteOverField C) (hR : ExistsEtaleChartForValuedFunctionFields vC) : IntegralClosureFiniteType vC :=
  h4 C vC hg hF (h3 h0 C vC hg hF (h2 C vC hg (h1 C vC hg hR)))

end Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness
