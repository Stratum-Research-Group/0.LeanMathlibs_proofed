import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationSetting
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

noncomputable def grothendieckGroup {Ω : Type u} [Field Ω] (C : Subfield Ω) {r s : ℕ} (x : Fin r → Ω)
    (W : Fin s → Ω) (θ : Ω) : IntermediateField C Ω :=
  IntermediateField.adjoin C (Set.range x ∪ Set.range W ∪ {θ})

noncomputable def evalWeight {Ω : Type u} [Field Ω] (C : Subfield Ω) {s : ℕ} (W : Fin s → Ω) :
    MvPolynomial (Fin s) C →+* Ω := (MvPolynomial.aeval W).toRingHom

noncomputable def uniformizerMonomial {Ω : Type u} [Field Ω] {ι : Type} [Fintype ι] {p : ℕ} (t : ι → Ω)
    (I : ι → Fin p) : Ω := ∏ j, t j ^ (I j : ℕ)

def IsSemistableShape {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) {r s : ℕ}
    (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω) : Prop :=
  ((∀ i, x i ≠ 0) ∧ ∀ (a : Fin r → ℤ) (γ : C), γ ≠ 0 → ∏ i, w (x i) ^ a i = w (γ : Ω) → a = 0) ∧
  (∀ P : MvPolynomial (Fin s) C, (∀ d, w ((P.coeff d : C) : Ω) ≤ 1) → (∃ d, w ((P.coeff d : C) : Ω) = 1) →
    w (evalWeight C W P) = 1) ∧
  (w θ ≤ 1 ∧ ∃ P : Polynomial (MvPolynomial (Fin s) C),
    (∀ n d, w (((P.coeff n).coeff d : C) : Ω) ≤ 1) ∧ w (evalWeight C W P.leadingCoeff) = 1 ∧
    (P.map (evalWeight C W)).eval θ = 0 ∧ w ((P.map (evalWeight C W)).derivative.eval θ) = 1) ∧
  (∀ b ∈ grothendieckGroup C x W θ, b ≠ 0 → ∃ (γ : C) (a : Fin r → ℤ), γ ≠ 0 ∧
    w b = w (γ : Ω) * ∏ i, w (x i) ^ a i) ∧
  (∀ u ∈ grothendieckGroup C x W θ, w u = 1 → ∃ (Q : Polynomial (MvPolynomial (Fin s) C))
    (D : MvPolynomial (Fin s) C), (∀ n d, w (((Q.coeff n).coeff d : C) : Ω) ≤ 1) ∧
    (∀ d, w ((D.coeff d : C) : Ω) ≤ 1) ∧ w (evalWeight C W D) = 1 ∧
    w (u - (Q.map (evalWeight C W)).eval θ / evalWeight C W D) < 1)

def immersionAdjoint {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {C : Subfield Ω}
    (K : IntermediateField C Ω) (z : Ω) : Prop :=
  ∀ a ∈ IntermediateField.adjoin K ({z} : Set Ω), a ≠ 0 → ∃ b ∈ K, w (a - b) < w a

def HasNoAlgebraicImmersion {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {C : Subfield Ω}
    (K : IntermediateField C Ω) : Prop :=
  ∀ z : Ω, IsAlgebraic K z → immersionAdjoint w K z → z ∈ K

def primeIdealOfKernel {Ω : Type u} [Field Ω] (p : ℕ) (w : Valuation Ω ℝ≥0) {C : Subfield Ω}
    (K : IntermediateField C Ω) : Prop :=
  ∀ z : Ω, z ^ p ∈ K → immersionAdjoint w K z → z ∈ K

def SemistableSpecialFiberCondition {Ω : Type u} [Field Ω] (p : ℕ) (w : Valuation Ω ℝ≥0) {C : Subfield Ω}
    (K : IntermediateField C Ω) : Prop :=
  ∀ y : Ω, y ^ p - y ∈ K → immersionAdjoint w K y → y ∈ K

def orthogonalPullback {Ω : Type u} [Field Ω] (p : ℕ) (w : Valuation Ω ℝ≥0) {C : Subfield Ω} {r s : ℕ}
    (x : Fin r → Ω) (W : Fin s → Ω) (K : IntermediateField C Ω) : Prop :=
  (∀ a ∈ K, ∃ c : (Fin r ⊕ Fin s → Fin p) → Ω, (∀ I, c I ∈ K) ∧
    a = ∑ I, uniformizerMonomial (Sum.elim x W) I * c I ^ p) ∧
  ∀ c : (Fin r ⊕ Fin s → Fin p) → Ω, (∀ I, c I ∈ K) →
    w (∑ I, uniformizerMonomial (Sum.elim x W) I * c I ^ p) =
      Finset.univ.sup fun I => w (uniformizerMonomial (Sum.elim x W) I * c I ^ p)

def ExistsSemistableNormalForm {Ω : Type u} [Field Ω] (p : ℕ) (C : Subfield Ω) {r s : ℕ} (x : Fin r → Ω)
    (W : Fin s → Ω) (θ : Ω) : Prop :=
  ∀ a ∈ grothendieckGroup C x W θ, ∃ h ∈ grothendieckGroup C x W θ, ∃ c : (Fin r ⊕ Fin s → Fin p) → Ω,
    (∀ I, c I ∈ grothendieckGroup C x W θ) ∧ (∀ I, (∀ j, (I j : ℕ) = 0) → c I = 0) ∧
    a - (h ^ p - h) = ∑ I, uniformizerMonomial (Sum.elim x W) I * c I ^ p

def linkOfVertex (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (L : IntermediateField C Ω) (r s : ℕ), Algebra.EssFiniteType C L →
    invariant w L r s 0 → ∃ (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω) (F : IntermediateField C Ω),
      IsSemistableShape w C x W θ ∧ (F : Set Ω) = henselization w (grothendieckGroup C x W θ) ∧ (F : Set Ω) ⊆ henselization w L ∧
      ∀ a ∈ henselization w L, IsAlgebraic F a ∧ immersionAdjoint w F a

def linkOfEdge (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (r s : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω)
    (K : IntermediateField C Ω), IsSemistableShape w C x W θ → (K : Set Ω) = henselization w (grothendieckGroup C x W θ) →
      orthogonalPullback p w x W K

def linkOfFace (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (r s : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω)
    (K : IntermediateField C Ω), IsSemistableShape w C x W θ → (K : Set Ω) = henselization w (grothendieckGroup C x W θ) →
      orthogonalPullback p w x W K → primeIdealOfKernel p w K

def linkOfVertexNormalForm (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (r s : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω),
    IsSemistableShape w C x W θ → ExistsSemistableNormalForm p C x W θ

def linkDimension (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (r s : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω)
    (K : IntermediateField C Ω), IsSemistableShape w C x W θ → (K : Set Ω) = henselization w (grothendieckGroup C x W θ) →
      orthogonalPullback p w x W K → ExistsSemistableNormalForm p C x W θ → SemistableSpecialFiberCondition p w K

def linkEulerCharacteristic (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C →
    (∀ (r s : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω) (K : IntermediateField C Ω),
      IsSemistableShape w C x W θ → (K : Set Ω) = henselization w (grothendieckGroup C x W θ) → primeIdealOfKernel p w K ∧ SemistableSpecialFiberCondition p w K) →
    ∀ (r s : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω) (F : IntermediateField C Ω),
      IsSemistableShape w C x W θ → (F : Set Ω) = henselization w (grothendieckGroup C x W θ) → HasNoAlgebraicImmersion w F

def grothendieckGroupEssFiniteType {Ω : Type u} [Field Ω] (C : Subfield Ω) : Prop :=
  ∀ (r s : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω), Algebra.EssFiniteType C (grothendieckGroup C x W θ)

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm
