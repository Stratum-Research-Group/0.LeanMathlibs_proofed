import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.StrongFamilies.StrongFamily
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis

noncomputable def valuationOn {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)
    (L : IntermediateField k Ω) : Valuation L ℝ≥0 := w.comap (algebraMap L Ω)

def thickness {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)
    (L : IntermediateField k Ω) : Prop := Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.StrongFamily.IsThick k (valuationOn w L)

structure GoodFrame {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)
    (L : IntermediateField k Ω) {n : ℕ} (τ : Fin n → Ω) (E : ℝ≥0) (d : Fin n → Derivation k L L) :
    Prop where
  one_le : 1 ≤ E
  mem : ∀ i, τ i ∈ L
  le_one : ∀ i, w (τ i) ≤ 1
  ge : ∀ i, 1 ≤ E * w (τ i)
  dual : ∀ (i j : Fin n) (t : L), (t : Ω) = τ j → ((d i t : L) : Ω) = if i = j then τ j else 0
  bound : ∀ (i : Fin n) (h : L), w ((d i h : L) : Ω) ≤ E * w (h : Ω)
  comm : ∀ (i j : Fin n) (h : L), d i (d j h) = d j (d i h)

structure GoodBasisData {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)
    (L : IntermediateField k Ω) {n : ℕ} (τ : Fin n → Ω) (E : ℝ≥0) (d : Fin n → Derivation k L L) :
    Prop where
  one_le : 1 ≤ E
  mem : ∀ i, τ i ∈ L
  indep : AlgebraicIndependent k τ
  alg : ∀ h ∈ L, IsAlgebraic (IntermediateField.adjoin k (Set.range τ)) h
  le_one : ∀ i, w (τ i) ≤ 1
  ge : ∀ i, 1 ≤ E * w (τ i)
  dual : ∀ (i j : Fin n) (t : L), (t : Ω) = τ j → ((d i t : L) : Ω) = if i = j then τ j else 0
  bound : ∀ (i : Fin n) (h : L), w ((d i h : L) : Ω) ≤ E * w (h : Ω)

def IsGoodBasis {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)
    (L : IntermediateField k Ω) {n : ℕ} (τ : Fin n → Ω) (E : ℝ≥0) : Prop :=
  ∃ d : Fin n → Derivation k L L, GoodBasisData w L τ E d

noncomputable def descFactorial {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {L : IntermediateField k Ω}
    (D : Derivation k L L) : ℕ → L → L
  | 0, h => h
  | j + 1, h => D (descFactorial D j h) - (j : L) * descFactorial D j h

def ExistsSectionLift {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (p : ℕ)
    (L : IntermediateField k Ω) {n : ℕ} (E : ℝ≥0) (d : Fin n → Derivation k L L) : Prop :=
  ∀ (i : Fin n) (h : L), w ((descFactorial (d i) p h : L) : Ω) ≤ w (p : Ω) * E ^ (4 * p) * w (h : Ω)

def IsTaylorExpansion {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] (L : IntermediateField k Ω) {n : ℕ}
    (τ : Fin n → Ω) (θ : L →ₐ[k] MvPowerSeries (Fin n) L) : Prop :=
  (∀ h : L, MvPowerSeries.constantCoeff (θ h) = h) ∧
  ∀ (i : Fin n) (t : L), (t : Ω) = τ i → θ t = MvPowerSeries.C t * (1 + MvPowerSeries.X i)

def ExistsGlobalSectionLift {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)
    (L : IntermediateField k Ω) {n : ℕ} (τ : Fin n → Ω) (E : ℝ≥0) : Prop :=
  ∃ θ : L →ₐ[k] MvPowerSeries (Fin n) L, IsTaylorExpansion L τ θ ∧
    ∀ (I : Fin n →₀ ℕ) (h : L),
      w ((MvPowerSeries.coeff I (θ h) : L) : Ω) ≤ E ^ (4 * I.degree) * w (h : Ω)

def ExistsUniformConstant {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (p : ℕ)
    (L : IntermediateField k Ω) {n : ℕ} (τ : Fin n → Ω) (d : Fin n → Derivation k L L) : Prop :=
  ∀ (π : k) (a : L), w (p : Ω) ≤ w (algebraMap k Ω π) → w (algebraMap k Ω π) < 1 → w (a : Ω) ≤ 1 →
    (∀ i, w ((d i a : L) : Ω) ≤ w (algebraMap k Ω π) * w (τ i)) →
    ∃ h : L, w ((a : Ω) - (h : Ω) ^ p) ≤ w (algebraMap k Ω π)

def baseConstant (p n : ℕ) : ℕ := 4 * p + n * (p - 1)

def linearConstant (p n : ℕ) : ℕ := baseConstant p n + n * (p - 1)

def constantSeq (p n : ℕ) : ℕ := linearConstant p n + 1

noncomputable def monomial {Ω : Type u} [Field Ω] {n p : ℕ} (t : Fin n → Ω) (a : Fin n → Fin p) : Ω :=
  ∏ i, t i ^ (a i : ℕ)

noncomputable def sumNorm {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] (L : IntermediateField k Ω) {n : ℕ}
    (τ₁ : Fin n → Ω) : IntermediateField k Ω := L ⊔ IntermediateField.adjoin k (Set.range τ₁)

noncomputable def xCoord {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {L : IntermediateField k Ω}
    {n p : ℕ} (τ₁ : Fin n → Ω) (x : (Fin n → Fin p) → L) : Ω := ∑ a, (x a : Ω) * monomial τ₁ a

noncomputable def yCoord {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {L : IntermediateField k Ω}
    {n p : ℕ} (τ : Fin n → Ω) (x : (Fin n → Fin p) → L) : Ω := ∑ a, (x a : Ω) ^ p * monomial τ a

noncomputable def multiplicity {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)
    {L : IntermediateField k Ω} {n p : ℕ} (τ : Fin n → Ω) (x : (Fin n → Fin p) → L) : ℝ≥0 :=
  Finset.univ.sup fun a => w ((x a : Ω) ^ p * monomial τ a)

def ExistsSemistableModelLocally {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (p : ℕ)
    (L : IntermediateField k Ω) {n : ℕ} (τ τ₁ : Fin n → Ω) (E : ℝ≥0) : Prop :=
  (∀ z ∈ sumNorm L τ₁, ∃ x : (Fin n → Fin p) → L, z = xCoord τ₁ x) ∧
  (∀ x : (Fin n → Fin p) → L, xCoord τ₁ x = 0 → x = 0) ∧
  ∀ x : (Fin n → Fin p) → L,
    multiplicity w τ x ≤ E ^ baseConstant p n * w (yCoord τ x) ∧
    w (xCoord τ₁ x ^ p - yCoord τ x) ≤ w (p : Ω) * multiplicity w τ x ∧
    w (xCoord τ₁ x) ^ p = w (yCoord τ x)

def ExistsSemistableModelGlobally {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (p : ℕ)
    (L : IntermediateField k Ω) {n : ℕ} (τ τ₁ : Fin n → Ω) (E ρ : ℝ≥0) : Prop :=
  (∀ x : (Fin n → Fin p) → L, w (xCoord τ₁ x) ≤ 1 → w (xCoord τ₁ x ^ p - yCoord τ x) ≤ ρ) ∧
  (∀ x x' : (Fin n → Fin p) → L, w (xCoord τ₁ x) ≤ 1 → w (xCoord τ₁ x') ≤ 1 →
    w (xCoord τ₁ x - xCoord τ₁ x') ≤ ρ → w (yCoord τ x - yCoord τ x') ≤ ρ) ∧
  (∀ x : (Fin n → Fin p) → L, xCoord τ₁ x = 1 → w (yCoord τ x - 1) ≤ ρ) ∧
  (∀ x x' x'' : (Fin n → Fin p) → L, w (xCoord τ₁ x) ≤ 1 → w (xCoord τ₁ x') ≤ 1 →
    xCoord τ₁ x'' = xCoord τ₁ x + xCoord τ₁ x' → w (yCoord τ x'' - (yCoord τ x + yCoord τ x')) ≤ ρ) ∧
  (∀ x x' x'' : (Fin n → Fin p) → L, w (xCoord τ₁ x) ≤ 1 → w (xCoord τ₁ x') ≤ 1 →
    xCoord τ₁ x'' = xCoord τ₁ x * xCoord τ₁ x' → w (yCoord τ x'' - yCoord τ x * yCoord τ x') ≤ ρ) ∧
  (∀ x : (Fin n → Fin p) → L, w (yCoord τ x) ≤ ρ ↔ w (xCoord τ₁ x) ^ p ≤ ρ) ∧
  ∀ y ∈ L, w y ≤ 1 → ∃ x : (Fin n → Fin p) → L,
    w (xCoord τ₁ x) ≤ 1 ∧ (∀ a, w (x a : Ω) ^ p ≤ E ^ linearConstant p n) ∧ w (yCoord τ x - y) ≤ ρ

def SemistableModelUnique {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (p : ℕ)
    (L : IntermediateField k Ω) {n : ℕ} (τ τ₁ : Fin n → Ω) (E : ℝ≥0) (d : Fin n → Derivation k L L) :
    Prop :=
  ∀ E₁ : ℝ≥0, E₁ ^ p = E → ∃ d₁ : Fin n → Derivation k (sumNorm L τ₁) (sumNorm L τ₁),
    GoodFrame w (sumNorm L τ₁) τ₁ E₁ d₁ ∧
    (∀ (i : Fin n) (h : L) (h' : sumNorm L τ₁), (h' : Ω) = h →
      ((d₁ i h' : sumNorm L τ₁) : Ω) = (p : Ω) * ((d i h : L) : Ω)) ∧
    ∀ (i : Fin n) (x : (Fin n → Fin p) → L) (z : sumNorm L τ₁) (y : L), (z : Ω) = xCoord τ₁ x →
      (y : Ω) = yCoord τ x →
      w (((d₁ i z : sumNorm L τ₁) : Ω) ^ p - ((d i y : L) : Ω)) ≤ w (p : Ω) * E ^ constantSeq p n * w (y : Ω)

def ExistsSemistableReduction {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (p : ℕ)
    (L : IntermediateField k Ω) {n : ℕ} (τ τ₁ : Fin n → Ω) (E ρ : ℝ≥0)
    (d : Fin n → Derivation k L L) : Prop :=
  ExistsSemistableModelLocally w p L τ τ₁ E ∧ ExistsSemistableModelGlobally w p L τ τ₁ E ρ ∧ SemistableModelUnique w p L τ τ₁ E d

def ExistsSemistableReductionOfFrame : Prop :=
  ∀ (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] [CharZero k] (w : Valuation Ω ℝ≥0) (p : ℕ)
    [Fact p.Prime], Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)) → w (p : Ω) < 1 →
    ∀ (L : IntermediateField k Ω) (n : ℕ) (τ τ₁ : Fin n → Ω) (E ρ : ℝ≥0)
      (d : Fin n → Derivation k L L), GoodFrame w L τ E d → (∀ i, τ₁ i ^ p = τ i) → ρ ^ 2 = w (p : Ω) →
      E ^ constantSeq p n * ρ < 1 → ExistsSectionLift w p L E d → ExistsUniformConstant w p L τ d → ExistsSemistableReduction w p L τ τ₁ E ρ d

def ExistsFrameOfBasis : Prop :=
  ∀ (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] [CharZero k] (w : Valuation Ω ℝ≥0)
    (L : IntermediateField k Ω) (n : ℕ) (τ : Fin n → Ω) (E : ℝ≥0) (d : Fin n → Derivation k L L),
    GoodBasisData w L τ E d → GoodFrame w L τ E d

def ExistsBasisLift : Prop :=
  ∀ (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] [CharZero k] (w : Valuation Ω ℝ≥0) (p : ℕ)
    [Fact p.Prime] (L : IntermediateField k Ω) (n : ℕ) (τ τ₁ : Fin n → Ω) (E E₁ : ℝ≥0)
    (d : Fin n → Derivation k L L) (d₁ : Fin n → Derivation k (sumNorm L τ₁) (sumNorm L τ₁)),
    GoodBasisData w L τ E d → (∀ i, τ₁ i ^ p = τ i) → GoodFrame w (sumNorm L τ₁) τ₁ E₁ d₁ →
    GoodBasisData w (sumNorm L τ₁) τ₁ E₁ d₁

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis
