import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.ValuationBasis
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

abbrev residueFieldKaehler {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) : Type u :=
  IsLocalRing.ResidueField w.valuationSubring

noncomputable def rationalRank {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (a : Ω) : residueFieldKaehler w :=
  if h : w a ≤ 1 then IsLocalRing.residue _ ⟨a, (Valuation.mem_valuationSubring_iff w a).2 h⟩ else 0

noncomputable def residueFieldAt {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {C : Subfield Ω} (K : IntermediateField C Ω) :
    Subfield (residueFieldKaehler w) :=
  Subfield.closure (rationalRank w '' {a | a ∈ K ∧ w a ≤ 1})

def ResidueFieldFiniteType (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (L : IntermediateField C Ω) (r s : ℕ), Algebra.EssFiniteType C L →
    invariant w L r s 0 → ∃ K : IntermediateField (residueFieldAt w (⊥ : IntermediateField C Ω)) (residueFieldKaehler w),
      K.toSubfield = residueFieldAt w L ∧ Algebra.EssFiniteType (residueFieldAt w (⊥ : IntermediateField C Ω)) K ∧
      PerfectField (residueFieldAt w (⊥ : IntermediateField C Ω))

def SeparatingData : Prop :=
  ∀ (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [PerfectField k] (K : IntermediateField k κ)
    [Algebra.EssFiniteType k K], ∃ (n : ℕ) (Wb : Fin n → K) (α : K), AlgebraicIndependent k Wb ∧
      IsSeparable (adjoin k (Set.range Wb)) α ∧
      ∀ y : K, ∃ h : Polynomial (adjoin k (Set.range Wb)), Polynomial.aeval α h = y

def liftResidue (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (L : IntermediateField C Ω) (r s : ℕ), Algebra.EssFiniteType C L →
    invariant w L r s 0 → ∀ K : IntermediateField (residueFieldAt w (⊥ : IntermediateField C Ω)) (residueFieldKaehler w),
    K.toSubfield = residueFieldAt w L → ∀ (n : ℕ) (Wb : Fin n → K) (α : K),
    AlgebraicIndependent (residueFieldAt w (⊥ : IntermediateField C Ω)) Wb →
    IsSeparable (adjoin (residueFieldAt w (⊥ : IntermediateField C Ω)) (Set.range Wb)) α →
    (∀ y : K, ∃ h : Polynomial (adjoin (residueFieldAt w (⊥ : IntermediateField C Ω)) (Set.range Wb)),
      Polynomial.aeval α h = y) →
    ∃ (W : Fin s → Ω) (θ0 : Ω) (P : Polynomial (MvPolynomial (Fin s) C)),
      (∀ l, W l ∈ L) ∧ θ0 ∈ L ∧
      (∀ Q : MvPolynomial (Fin s) C, (∀ d, w ((Q.coeff d : C) : Ω) ≤ 1) →
        (∃ d, w ((Q.coeff d : C) : Ω) = 1) → w (evalWeight C W Q) = 1) ∧
      w θ0 ≤ 1 ∧ (∀ n d, w (((P.coeff n).coeff d : C) : Ω) ≤ 1) ∧ w (evalWeight C W P.leadingCoeff) = 1 ∧
      w ((P.map (evalWeight C W)).eval θ0) < 1 ∧ w ((P.map (evalWeight C W)).derivative.eval θ0) = 1 ∧
      ∀ u ∈ L, w u = 1 → ∃ (Q : Polynomial (MvPolynomial (Fin s) C)) (D : MvPolynomial (Fin s) C),
        (∀ n d, w (((Q.coeff n).coeff d : C) : Ω) ≤ 1) ∧ (∀ d, w ((D.coeff d : C) : Ω) ≤ 1) ∧
        w (evalWeight C W D) = 1 ∧ w (u - (Q.map (evalWeight C W)).eval θ0 / evalWeight C W D) < 1

def ResidueFieldFinite (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (L : IntermediateField C Ω) (r s : ℕ), Algebra.EssFiniteType C L →
    invariant w L r s 0 → ∃ K : IntermediateField (residueFieldAt w (⊥ : IntermediateField C Ω)) (residueFieldKaehler w),
      K.toSubfield = residueFieldAt w L ∧ Algebra.EssFiniteType (residueFieldAt w (⊥ : IntermediateField C Ω)) K

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation
